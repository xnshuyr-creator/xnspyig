import json
import os
import random
import re
import shutil
import ssl
import subprocess
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlsplit

from instagrapi import Client
from instagrapi.exceptions import FeedbackRequired, LoginRequired, PleaseWaitFewMinutes

STOP_EXCEPTIONS = (PleaseWaitFewMinutes, FeedbackRequired, LoginRequired)
HOST = '0.0.0.0'
PORT = int(os.environ.get('PORT', 8765))
PANEL_PASSWORD = 'XNSIGV3'
SAAVN_API_BASE = 'https://newsvaan-1.onrender.com'
XYT_API_BASE = 'https://xnsapi.up.railway.app'
XYT_API_KEY = '887a074a7da4a38ceea267bae71191821789b36279dd651fbc18615388901b8d'
MAX_IG_VIDEO_MB = 35.0
SSL_CTX = ssl._create_unverified_context()
BASE_DIR = Path(__file__).resolve().parent
XNS_TXT = BASE_DIR / 'xns.txt'

if not XNS_TXT.exists():
    XNS_TXT.write_text('Hello everyone!\n', encoding='utf-8')


class Engine:
    def __init__(self):
        self.lock = threading.Lock()
        self.running = False
        self.stop_event = threading.Event()
        self.task_stop_event = threading.Event()
        self.accounts = []
        self.agent_workers = []
        self.total_agents = 10
        self.thread_id = ''
        self.thread_title = ''
        self.locked_name = ''
        self.name_lock_active = False
        self.nc_reverts = 0
        self.mode = 'normal'          # 'normal', 'slide', 'tts', 'song', or 'userbot'
        self.tts_file_path = None
        self.tts_duration_ms = 2000
        self.reply_targets = []
        self.seen_chat_msg_ids = set()
        self.reacted_msg_ids = set()
        self.auto_react_emoji = ''
        self.songs_served = 0
        self.sent_count = 0
        self.failed_count = 0
        self.wave_count = 0
        self.start_ts = time.time()

        # XNS V2 IG Userbot State
        self.admin_username = ''
        self.admin_pk = ''
        self.coadmins = {}            # pk_str -> username
        self.user_cache = {}          # pk_str -> username
        self.bot_mode = 'eco'         # 'eco' | 'rage'
        self.rotate_mode = False      # Round-robin turn rotation in !eco mode
        self.rotate_cursor = 0
        self.cached_gcs = []          # List of {'id': str, 'title': str}
        self.last_help_msg = None     # {'item_id': str, 'client_context': str, 'tid': str}
        self.auto_replies = {}        # trigger_lower -> response_text
        self.profile_backups = {}     # bot_pk -> {'full_name': str, 'biography': str, 'dp_path': Path | None}

        # Overclocked 64-worker pool for zero-delay execution
        self.cmd_pool = ThreadPoolExecutor(max_workers=64)

        self.logs = []
        self.worker_thread = None

        self.guard_thread = threading.Thread(target=self._name_guard_loop, daemon=True)
        self.guard_thread.start()

    def add_log(self, level, text):
        ts = time.strftime('%H:%M:%S')
        with self.lock:
            self.logs.insert(0, {'time': ts, 'level': level, 'text': text})
            if len(self.logs) > 160:
                self.logs.pop()

    def clear_logs(self):
        with self.lock:
            self.logs.clear()
        return {'ok': True}

    def _get_responder_accounts(self):
        """Returns responder bot(s) based on !eco / !rage and !rotate settings."""
        with self.lock:
            accs = list(self.accounts)
            bmode = self.bot_mode
            rot = self.rotate_mode
            if not accs:
                return []
            if bmode == 'rage':
                return accs
            if rot and len(accs) > 1:
                chosen = accs[self.rotate_cursor % len(accs)]
                self.rotate_cursor += 1
                return [chosen]
            return [accs[0]]

    def _find_bot_account(self, identifier):
        """Finds a connected bot account by @username or 1-based index."""
        clean = str(identifier).strip().lstrip('@').lower()
        with self.lock:
            accs = list(self.accounts)
        if not accs:
            return None, -1
        if clean.isdigit():
            idx = int(clean) - 1
            if 0 <= idx < len(accs):
                return accs[idx], idx
        for idx, a in enumerate(accs):
            if a['username'].lower() == clean:
                return a, idx
        return None, -1

    def _private_lookup_user(self, cl, username):
        """Resolves any Instagram username using authenticated private APIs."""
        clean_u = username.strip().lstrip('@').lower()

        try:
            res = cl.private_request('users/search/', params={'q': clean_u, 'count': '10'})
            for u in res.get('users', []):
                if str(u.get('username', '')).lower() == clean_u:
                    pk_str = str(u.get('pk', ''))
                    if pk_str:
                        info_res = cl.private_request(f'users/{pk_str}/info/')
                        user_dict = info_res.get('user') or u
                        return pk_str, user_dict
        except Exception:
            pass

        try:
            res = cl.private_request(f'users/{clean_u}/usernameinfo/')
            user_dict = res.get('user') or {}
            pk_str = str(user_dict.get('pk', ''))
            if pk_str:
                return pk_str, user_dict
        except Exception:
            pass

        u_obj = cl.user_info_by_username(clean_u)
        pk_str = str(u_obj.pk)
        user_dict = {
            'pk': pk_str,
            'username': u_obj.username,
            'full_name': getattr(u_obj, 'full_name', ''),
            'is_private': getattr(u_obj, 'is_private', False),
            'is_verified': getattr(u_obj, 'is_verified', False),
            'is_business': getattr(u_obj, 'is_business', False),
            'follower_count': getattr(u_obj, 'follower_count', 0),
            'following_count': getattr(u_obj, 'following_count', 0),
            'media_count': getattr(u_obj, 'media_count', 0),
            'biography': getattr(u_obj, 'biography', ''),
            'external_url': getattr(u_obj, 'external_url', ''),
            'category': getattr(u_obj, 'category_name', ''),
            'profile_pic_url': str(getattr(u_obj, 'profile_pic_url_hd', None) or getattr(u_obj, 'profile_pic_url', '') or ''),
        }
        return pk_str, user_dict

    def _backup_bot_profile(self, acc):
        """Saves original name, bio, and profile pic of a bot account once before cloning."""
        b_pk = acc['pk']
        with self.lock:
            if b_pk in self.profile_backups:
                return
        cl = acc['cl']
        try:
            res = cl.private_request('accounts/current_user/', params={'edit': 'true'})
            u = res.get('user') or {}
            orig_name = u.get('full_name') or ''
            orig_bio = u.get('biography') or ''
            pic_url = (
                (u.get('hd_profile_pic_url_info') or {}).get('url')
                or u.get('profile_pic_url')
                or ''
            )
            dp_backup = None
            if pic_url:
                dp_backup = BASE_DIR / f'xns_backup_dp_{b_pk}.jpg'
                req = urllib.request.Request(str(pic_url), headers={'User-Agent': 'Mozilla/5.0'})
                with urllib.request.urlopen(req, timeout=20, context=SSL_CTX) as resp:
                    dp_backup.write_bytes(resp.read())
            with self.lock:
                self.profile_backups[b_pk] = {
                    'full_name': orig_name,
                    'biography': orig_bio,
                    'dp_path': dp_backup if (dp_backup and dp_backup.exists() and dp_backup.stat().st_size > 100) else None,
                }
        except Exception:
            with self.lock:
                self.profile_backups[b_pk] = {
                    'full_name': acc['username'],
                    'biography': '',
                    'dp_path': None,
                }

    def _apply_profile_to_bot(self, acc, new_name, new_bio, dp_file_path):
        """Applies display name, bio, and profile picture onto a bot account."""
        cl = acc['cl']
        try:
            cl.account_edit(full_name=new_name, biography=new_bio)
        except Exception:
            try:
                cl.private_request(
                    'accounts/edit_profile/',
                    data={
                        'first_name': new_name,
                        'biography': new_bio,
                        'username': acc['username'],
                    },
                )
            except Exception:
                pass

        if dp_file_path and Path(dp_file_path).exists():
            try:
                cl.account_change_picture(Path(dp_file_path))
            except Exception:
                try:
                    upload_id = str(int(time.time() * 1000))
                    img_bytes = Path(dp_file_path).read_bytes()
                    upload_name = f'{upload_id}_0_{random.randint(1000000000, 9999999999)}'
                    headers = {
                        'X_FB_PHOTO_WATERFALL_ID': str(uuid.uuid4()),
                        'X-Instagram-Rupload-Params': json.dumps({
                            'media_type': '1',
                            'upload_id': upload_id,
                        }),
                        'Offset': '0',
                        'X-Entity-Name': upload_name,
                        'X-Entity-Length': str(len(img_bytes)),
                        'X-Entity-Type': 'image/jpeg',
                        'Content-Type': 'application/octet-stream',
                    }
                    cl.private.post(
                        f'https://i.instagram.com/rupload_igphoto/{upload_name}',
                        data=img_bytes,
                        headers=headers,
                        timeout=30,
                    )
                    cl.private_request('accounts/change_profile_picture/', data={'upload_id': upload_id})
                except Exception:
                    pass

    def _clone_user_onto_bots(self, target_username, all_bots=False):
        """Clones target user's name, bio, and HD DP onto Main Bot or All Bots."""
        with self.lock:
            accs = list(self.accounts)
        if not accs:
            return False, 'No active bots.'
        targets = accs if all_bots else [accs[0]]
        main_cl = accs[0]['cl']

        _, raw_u = self._private_lookup_user(main_cl, target_username)
        t_name = (raw_u.get('full_name') or raw_u.get('username') or target_username).strip()
        t_bio = (raw_u.get('biography') or '').strip()
        hd_pic_url = (
            (raw_u.get('hd_profile_pic_url_info') or {}).get('url')
            or ((raw_u.get('hd_profile_pic_versions') or [{}])[-1]).get('url')
            or raw_u.get('profile_pic_url')
            or ''
        )

        clone_dp = BASE_DIR / f'xns_clone_tmp_{uuid.uuid4().hex[:6]}.jpg'
        has_dp = False
        if hd_pic_url:
            try:
                req = urllib.request.Request(str(hd_pic_url), headers={'User-Agent': 'Mozilla/5.0'})
                with urllib.request.urlopen(req, timeout=25, context=SSL_CTX) as resp:
                    clone_dp.write_bytes(resp.read())
                has_dp = clone_dp.exists() and clone_dp.stat().st_size > 150
            except Exception:
                has_dp = False

        try:
            def _do_one(bot_acc):
                self._backup_bot_profile(bot_acc)
                self._apply_profile_to_bot(bot_acc, t_name, t_bio, clone_dp if has_dp else None)

            futs = [self.cmd_pool.submit(_do_one, b) for b in targets]
            for f in futs:
                f.result()
            return True, t_name
        finally:
            if clone_dp.exists():
                try:
                    clone_dp.unlink()
                except Exception:
                    pass

    def _reset_bots_profile(self, specific_bot_ident='', all_bots=False):
        """Restores original profile name, bio, and DP from backup."""
        with self.lock:
            accs = list(self.accounts)
        if not accs:
            return False, 'No active bots.'

        if all_bots:
            targets = accs
        elif specific_bot_ident:
            found, _ = self._find_bot_account(specific_bot_ident)
            targets = [found] if found else [accs[0]]
        else:
            targets = [accs[0]]

        restored = []
        for b in targets:
            with self.lock:
                bk = self.profile_backups.get(b['pk'])
            if bk:
                self._apply_profile_to_bot(b, bk['full_name'], bk['biography'], bk['dp_path'])
                restored.append(f"@{b['username']}")
        if not restored:
            return False, 'Koi backup profile nahi mila (pehle !clone use karo).'
        return True, ', '.join(restored)

    def _shortcode_to_media_pk(self, code):
        alphabet = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_'
        media_id = 0
        for ch in code:
            if ch in alphabet:
                media_id = media_id * 64 + alphabet.index(ch)
        return str(media_id)

    def _send_ig_photo_direct(self, cl, target_tid, jpg_path):
        tid_str = str(target_tid)
        if hasattr(cl, 'direct_send_photo'):
            try:
                return cl.direct_send_photo(jpg_path, thread_ids=[int(tid_str) if tid_str.isdigit() else tid_str])
            except Exception:
                pass

        upload_id = str(int(time.time() * 1000)) + str(random.randint(100, 999))
        img_bytes = jpg_path.read_bytes()
        rupload_params = {
            'retry_context': '{"num_step_auto_retry":0,"num_reupload":0,"num_step_manual_retry":0}',
            'media_type': '1',
            'xsharing_user_ids': '[]',
            'upload_id': upload_id,
            'image_compression': '{"lib_name":"moz","lib_version":"3.1.m","quality":"85"}',
        }
        upload_name = f'{upload_id}_0_{random.randint(1000000000, 9999999999)}'
        headers = {
            'X_FB_PHOTO_WATERFALL_ID': str(uuid.uuid4()),
            'X-Instagram-Rupload-Params': json.dumps(rupload_params),
            'Offset': '0',
            'X-Entity-Name': upload_name,
            'X-Entity-Length': str(len(img_bytes)),
            'X-Entity-Type': 'image/jpeg',
            'Content-Type': 'application/octet-stream',
        }
        resp = cl.private.post(
            f'https://i.instagram.com/rupload_igphoto/{upload_name}',
            data=img_bytes,
            headers=headers,
            timeout=35,
        )
        resp.raise_for_status()

        c_ctx = str(uuid.uuid4())
        return cl.private_request(
            'direct_v2/threads/broadcast/configure_photo/',
            data={
                'action': 'send_item',
                'thread_ids': f'[{tid_str}]',
                'client_context': c_ctx,
                'offline_threading_id': c_ctx,
                'upload_id': upload_id,
                'allow_full_aspect_ratio': 'true',
            },
        )

    def _send_ig_video_direct(self, cl, target_tid, mp4_path):
        tid_str = str(target_tid)
        if hasattr(cl, 'direct_send_video'):
            try:
                return cl.direct_send_video(mp4_path, thread_ids=[int(tid_str) if tid_str.isdigit() else tid_str])
            except Exception:
                pass

        upload_id = str(int(time.time() * 1000)) + str(random.randint(100, 999))
        vid_bytes = mp4_path.read_bytes()
        rupload_params = {
            'retry_context': '{"num_step_auto_retry":0,"num_reupload":0,"num_step_manual_retry":0}',
            'media_type': '2',
            'xsharing_user_ids': '[]',
            'upload_id': upload_id,
            'upload_media_height': '1280',
            'upload_media_width': '720',
            'upload_media_duration_ms': '15000',
        }
        upload_name = f'{upload_id}_0_{random.randint(1000000000, 9999999999)}'
        headers = {
            'X_FB_VIDEO_WATERFALL_ID': str(uuid.uuid4()),
            'X-Instagram-Rupload-Params': json.dumps(rupload_params),
            'Offset': '0',
            'X-Entity-Name': upload_name,
            'X-Entity-Length': str(len(vid_bytes)),
            'X-Entity-Type': 'video/mp4',
            'Content-Type': 'application/octet-stream',
        }
        resp = cl.private.post(
            f'https://i.instagram.com/rupload_igvideo/{upload_name}',
            data=vid_bytes,
            headers=headers,
            timeout=90,
        )
        resp.raise_for_status()

        c_ctx = str(uuid.uuid4())
        return cl.private_request(
            'direct_v2/threads/broadcast/configure_video/',
            data={
                'action': 'send_item',
                'thread_ids': f'[{tid_str}]',
                'client_context': c_ctx,
                'offline_threading_id': c_ctx,
                'upload_id': upload_id,
                'video_result': '',
            },
        )

    def _send_direct_raw(self, cl, target_tid, text, reply_to_obj=None):
        """Sends text via private_request for instant delivery and exact item_id tracking."""
        tid_str = str(target_tid)
        req_ctx = str(uuid.uuid4())
        payload = {
            'text': text,
            'thread_ids': f'[{tid_str}]',
            'client_context': req_ctx,
            'offline_threading_id': req_ctx,
            'action': 'send_item',
        }
        if reply_to_obj is not None:
            if isinstance(reply_to_obj, dict):
                r_id = reply_to_obj.get('id', '')
                r_ctx = reply_to_obj.get('client_context', '')
            else:
                r_id = str(getattr(reply_to_obj, 'id', ''))
                r_ctx = str(getattr(reply_to_obj, 'client_context', ''))
            if r_id:
                payload['replied_to_item_id'] = r_id
                if r_ctx:
                    payload['replied_to_client_context'] = r_ctx

        try:
            res = cl.private_request('direct_v2/threads/broadcast/text/', data=payload)
            item_id = ''
            if isinstance(res, dict):
                p = res.get('payload') or {}
                if isinstance(p, dict) and p.get('item_id'):
                    item_id = str(p['item_id'])
                elif res.get('item_id'):
                    item_id = str(res['item_id'])
            return {'item_id': item_id, 'client_context': req_ctx, 'raw': res}
        except Exception:
            raw_m = reply_to_obj.get('raw_msg') if isinstance(reply_to_obj, dict) else reply_to_obj
            try:
                m = cl.direct_send(text, thread_ids=[tid_str], reply_to_message=raw_m) if raw_m else cl.direct_send(text, thread_ids=[tid_str])
            except Exception:
                m = cl.direct_send(text, thread_ids=[tid_str])
            return {
                'item_id': str(getattr(m, 'id', '') or ''),
                'client_context': str(getattr(m, 'client_context', '') or req_ctx),
                'raw': m,
            }

    def _edit_direct_message(self, cl, tid, item_id, new_text):
        tid_str = str(tid)
        item_str = str(item_id).strip()
        if not item_str:
            return False

        try:
            c_ctx = str(uuid.uuid4())
            res = cl.private_request(
                f'direct_v2/threads/{tid_str}/items/{item_str}/edit/',
                data={
                    'text': new_text,
                    'client_context': c_ctx,
                    'offline_threading_id': c_ctx,
                },
            )
            if isinstance(res, dict) and res.get('status') == 'ok':
                return True
        except Exception:
            pass

        try:
            c_ctx = str(uuid.uuid4())
            res = cl.private_request(
                'direct_v2/threads/broadcast/edit_text/',
                data={
                    'text': new_text,
                    'item_id': item_str,
                    'thread_ids': f'[{tid_str}]',
                    'client_context': c_ctx,
                    'offline_threading_id': c_ctx,
                    'action': 'edit_item',
                },
            )
            if isinstance(res, dict) and res.get('status') == 'ok':
                return True
        except Exception:
            pass

        if hasattr(cl, 'direct_message_edit'):
            try:
                cl.direct_message_edit(int(tid_str) if tid_str.isdigit() else tid_str, item_str, new_text)
                return True
            except Exception:
                pass

        return False

    def _resolve_latest_self_item_id(self, cl, tid, self_pk, target_ctx=''):
        try:
            items = self._fast_fetch_items(cl, tid, limit=6)
            for it in items:
                if it['user_id'] == str(self_pk):
                    if target_ctx and it.get('client_context') == target_ctx:
                        return it['id']
                    if 'XNS V2 IG' in it.get('text', ''):
                        return it['id']
        except Exception:
            pass
        return ''

    def _get_help_page_text(self, page_num):
        pages = {
            1: (
                "XNS V2 IG\n"
                "----------------\n"
                "!co\n"
                "!help\n"
                "!status\n"
                "!deco\n"
                "!xsong\n"
                "!react\n"
                "!gcs\n\n"
                "USE !p 2 for more commands*"
            ),
            2: (
                "XNS V2 IG\n"
                "----------------\n"
                "!active\n"
                "!ses\n"
                "!eco\n"
                "!rage\n"
                "!tts\n"
                "!ncp\n"
                "!freenc\n\n"
                "USE !p 3 for more commands*"
            ),
            3: (
                "XNS V2 IG\n"
                "----------------\n"
                "!slide\n"
                "!loop\n"
                "!poll\n"
                "!stopreact\n"
                "!stop\n"
                "!listadmins\n"
                "!ping\n\n"
                "USE !p 4 for more commands*"
            ),
            4: (
                "XNS V2 IG\n"
                "----------------\n"
                "!health\n"
                "!reel\n"
                "!pro\n"
                "!autoreply\n"
                "!delreply\n"
                "!listreplies\n"
                "!clone\n\n"
                "USE !p 5 for more commands*"
            ),
            5: (
                "XNS V2 IG\n"
                "----------------\n"
                "!res\n"
                "!cloneall\n"
                "!resall\n"
                "!showbots\n"
                "!delbot\n"
                "!mainbot\n"
                "!botstat\n\n"
                "USE !p 6 for more commands*"
            ),
            6: (
                "XNS V2 IG\n"
                "----------------\n"
                "!rotate\n"
                "!say\n"
                "!reactall\n"
                "!sall\n"
                "!xyt\n\n"
                "USE !p 1 for main commands*"
            ),
        }
        return pages.get(page_num, pages[1])

    def _estimate_ig_creation_year(self, pk_val):
        try:
            pk_num = int(str(pk_val))
        except Exception:
            return 'Unknown'

        milestones = [
            (25000000, '2010–2011'),
            (250000000, '2012'),
            (700000000, '2013'),
            (1600000000, '2014'),
            (2400000000, '2015'),
            (4300000000, '2016'),
            (6800000000, '2017'),
            (9800000000, '2018'),
            (26000000000, '2019'),
            (44000000000, '2020'),
            (50000000000, '2021'),
            (57000000000, '2022'),
            (63000000000, '2023'),
            (69000000000, '2024'),
            (75000000000, '2025'),
        ]
        for limit_pk, yr in milestones:
            if pk_num <= limit_pk:
                return f'~{yr}'
        return '~2026'

    def _prepare_ig_video_mp4(self, raw_mp4, out_mp4, duration_sec=0, target_mb=MAX_IG_VIDEO_MB):
        """Optimizes & auto-compresses any downloaded MP4 so Instagram DM accepts it cleanly."""
        ffmpeg_bin = self._find_ffmpeg()
        if not ffmpeg_bin:
            return raw_mp4

        size_mb = raw_mp4.stat().st_size / (1024 * 1024)

        if size_mb <= (target_mb - 3.0):
            res = subprocess.run(
                [
                    ffmpeg_bin, '-y', '-loglevel', 'error',
                    '-i', str(raw_mp4),
                    '-c:v', 'copy',
                    '-c:a', 'aac', '-b:a', '128k',
                    '-movflags', '+faststart',
                    str(out_mp4),
                ],
                capture_output=True,
                timeout=60,
            )
            if res.returncode == 0 and out_mp4.exists() and out_mp4.stat().st_size > 10_000:
                return out_mp4

        dur = float(duration_sec or 0)
        if dur > 1.0:
            target_total_kbps = int((target_mb * 8192 * 0.88) / dur)
            audio_kbps = 96
            video_kbps = max(250, min(1400, target_total_kbps - audio_kbps))
        else:
            video_kbps = 700
            audio_kbps = 96

        res = subprocess.run(
            [
                ffmpeg_bin, '-y', '-loglevel', 'error',
                '-i', str(raw_mp4),
                '-vf', "scale='min(854,iw)':-2",
                '-c:v', 'libx264', '-preset', 'veryfast',
                '-b:v', f'{video_kbps}k',
                '-maxrate', f'{int(video_kbps * 1.2)}k',
                '-bufsize', f'{video_kbps * 2}k',
                '-pix_fmt', 'yuv420p',
                '-c:a', 'aac', '-b:a', f'{audio_kbps}k',
                '-movflags', '+faststart',
                str(out_mp4),
            ],
            capture_output=True,
            timeout=180,
        )
        if res.returncode == 0 and out_mp4.exists() and out_mp4.stat().st_size > 10_000:
            return out_mp4

        return raw_mp4

    def _xyt_headers(self, url_str=''):
        headers = {'User-Agent': 'XNS-V2-IG/4.0'}
        if XYT_API_BASE in str(url_str) or str(url_str).startswith('/'):
            headers['X-API-Key'] = XYT_API_KEY
        return headers

    def _xyt_api_get_json(self, url, retries=2, timeout=75):
        """Calls XNS YOUTUBE API v4.0 with X-API-Key header and automatic retry."""
        last_err = None
        for attempt in range(retries + 1):
            try:
                req = urllib.request.Request(url, headers=self._xyt_headers(url))
                with urllib.request.urlopen(req, timeout=timeout, context=SSL_CTX) as resp:
                    return json.loads(resp.read().decode('utf-8', errors='replace'))
            except urllib.error.HTTPError as e:
                body = e.read().decode('utf-8', errors='replace')
                try:
                    err_json = json.loads(body)
                    if isinstance(err_json, dict) and err_json.get('error'):
                        last_err = RuntimeError(err_json['error'])
                    else:
                        last_err = e
                except Exception:
                    last_err = e
                if e.code in (502, 503, 504) and attempt < retries:
                    time.sleep(1.5)
                    continue
                raise last_err
            except Exception as e:
                last_err = e
                if attempt < retries:
                    time.sleep(1.5)
                    continue
                raise
        raise last_err or RuntimeError('XNS YouTube API request failed')

    def _xyt_stream_to_file(self, url, dest_path, timeout=150):
        req = urllib.request.Request(str(url), headers=self._xyt_headers(url))
        with urllib.request.urlopen(req, timeout=timeout, context=SSL_CTX) as dresp, open(dest_path, 'wb') as out_f:
            while True:
                chunk = dresp.read(65536)
                if not chunk:
                    break
                out_f.write(chunk)

    def _download_and_send_xyt(self, query_text, requester_user, cmd_msg_obj=None):
        """Fetches YouTube video from XNS YOUTUBE API v4.0 (/video + /stream?id=&type=video) with X-API-Key."""
        responders = self._get_responder_accounts()
        with self.lock:
            tid = self.thread_id
        if not responders or not tid:
            return

        main_cl = responders[0]['cl']
        self.add_log('INFO', f'[XYT v4] Searching "{query_text}" via {XYT_API_BASE} (by @{requester_user})')

        uid_tag = uuid.uuid4().hex[:6]
        raw_mp4 = BASE_DIR / f'xns_xyt_raw_{uid_tag}.mp4'
        final_mp4 = BASE_DIR / f'xns_xyt_ig_{uid_tag}.mp4'

        try:
            q_clean = query_text.strip()
            if q_clean.startswith(('http://', 'https://')):
                api_url = f'{XYT_API_BASE}/video?url={urllib.parse.quote(q_clean)}'
            else:
                api_url = f'{XYT_API_BASE}/video?query={urllib.parse.quote(q_clean)}'

            data = self._xyt_api_get_json(api_url, retries=2, timeout=75)

            if not data.get('ok'):
                raise RuntimeError(data.get('error') or 'YouTube API v4 returned no video.')

            title = data.get('title') or q_clean
            channel = data.get('channel') or data.get('uploader') or 'YouTube'
            duration = int(data.get('duration') or 0)
            video_id = str(data.get('video_id') or data.get('id') or '').strip()

            candidate_urls = []
            if video_id:
                candidate_urls.append(f'{XYT_API_BASE}/stream?id={urllib.parse.quote(video_id)}&type=video')
            if data.get('stream_url'):
                s_u = str(data['stream_url']).strip()
                if s_u.startswith('/'):
                    s_u = f'{XYT_API_BASE}{s_u}'
                if 'type=' not in s_u and '/stream' in s_u:
                    s_u += ('&type=video' if '?' in s_u else '?type=video')
                if s_u not in candidate_urls:
                    candidate_urls.append(s_u)
            if data.get('url'):
                d_u = str(data['url']).strip()
                if d_u not in candidate_urls:
                    candidate_urls.append(d_u)

            if not candidate_urls:
                raise RuntimeError('Stream URL missing in API v4 response.')

            self.add_log('INFO', f'[XYT v4] Downloading "{title}"...')
            dl_err = None
            for cand_url in candidate_urls:
                try:
                    self._xyt_stream_to_file(cand_url, raw_mp4, timeout=150)
                    if raw_mp4.exists() and raw_mp4.stat().st_size > 10_000:
                        dl_err = None
                        break
                except Exception as e:
                    dl_err = e
                    if raw_mp4.exists():
                        try:
                            raw_mp4.unlink()
                        except Exception:
                            pass

            if dl_err is not None or not raw_mp4.exists() or raw_mp4.stat().st_size < 10_000:
                raise RuntimeError(f'Video stream download failed: {dl_err or "empty file"}')

            ready_mp4 = self._prepare_ig_video_mp4(raw_mp4, final_mp4, duration_sec=duration, target_mb=MAX_IG_VIDEO_MB)
            final_mb = ready_mp4.stat().st_size / (1024 * 1024)
            mins, secs = divmod(duration, 60)
            dur_str = f'{mins}:{secs:02d}' if duration > 0 else 'N/A'

            caption = (
                f"🎬 {title}\n"
                f"👤 {channel} | ⏱ {dur_str} | 📦 {final_mb:.1f} MB\n"
                f"⚡ Requested by @{requester_user}"
            )

            for sender in responders:
                cl = sender['cl']
                uname = sender['username']
                try:
                    self._quote_reply_cmd(cl, tid, caption, cmd_msg_obj)
                    self._send_ig_video_direct(cl, tid, ready_mp4)
                    with self.lock:
                        sender['sent'] += 1
                        self.sent_count += 1
                        self.songs_served += 1
                    self.add_log('SENT', f'[XYT v4] Sent "{title}" ({final_mb:.1f} MB) via @{uname}!')
                except Exception as se:
                    with self.lock:
                        sender['failed'] += 1
                        self.failed_count += 1
                    self.add_log('ERROR', f'[XYT v4] Send fail @{uname}: {se}')
                    self._reply_by_mode(tid, f'❌ Video Upload Error: {se}', cmd_msg_obj, main_cl)

        except Exception as e:
            with self.lock:
                self.failed_count += 1
            self.add_log('ERROR', f'[XYT v4] Failed "{query_text}": {e}')
            try:
                self._reply_by_mode(tid, f'❌ !xyt Error ({query_text}): {e}', cmd_msg_obj, main_cl)
            except Exception:
                pass
        finally:
            for tmp_f in (raw_mp4, final_mp4):
                if tmp_f.exists():
                    try:
                        tmp_f.unlink()
                    except Exception:
                        pass

    def _download_and_send_reel(self, reel_url, requester_user, cmd_msg_obj=None):
        responders = self._get_responder_accounts()
        with self.lock:
            tid = self.thread_id
        if not responders or not tid:
            return

        main_cl = responders[0]['cl']
        clean_url = reel_url.strip().split('?')[0]
        self.add_log('INFO', f'[REEL] Fetching Reel from {clean_url} (by @{requester_user})')

        uid_tag = uuid.uuid4().hex[:6]
        reel_mp4 = BASE_DIR / f'xns_reel_{uid_tag}.mp4'

        try:
            sc_match = re.search(r'instagram\.com/(?:reel|reels|p|tv)/([A-Za-z0-9_-]+)', clean_url)
            if not sc_match:
                raise RuntimeError('Valid Instagram Reel/Post link daalo (e.g. https://www.instagram.com/reel/XXXX/)')

            shortcode = sc_match.group(1)
            media_pk = self._shortcode_to_media_pk(shortcode)
            video_url = ''

            try:
                m_res = main_cl.private_request(f'media/{media_pk}/info/')
                items = m_res.get('items') or []
                if items:
                    item0 = items[0]
                    v_vers = item0.get('video_versions') or []
                    if not v_vers and item0.get('carousel_media'):
                        for cm in item0['carousel_media']:
                            if cm.get('video_versions'):
                                v_vers = cm['video_versions']
                                break
                    if v_vers:
                        video_url = v_vers[0].get('url', '')
            except Exception:
                pass

            if not video_url:
                try:
                    m_info = main_cl.media_info(int(media_pk))
                    video_url = str(getattr(m_info, 'video_url', '') or '')
                except Exception:
                    pass

            if not video_url:
                raise RuntimeError('Is link se video URL nahi mila (Private account ya Photo post ho sakta hai).')

            dl_req = urllib.request.Request(str(video_url), headers={'User-Agent': 'Mozilla/5.0'})
            with urllib.request.urlopen(dl_req, timeout=50, context=SSL_CTX) as resp:
                reel_mp4.write_bytes(resp.read())

            if not reel_mp4.exists() or reel_mp4.stat().st_size < 1000:
                raise RuntimeError('Reel video file empty download hui.')

            for sender in responders:
                cl = sender['cl']
                uname = sender['username']
                try:
                    self._send_ig_video_direct(cl, tid, reel_mp4)
                    with self.lock:
                        sender['sent'] += 1
                        self.sent_count += 1
                    self.add_log('SENT', f'[REEL] Sent Reel to group via @{uname}!')
                except Exception as se:
                    with self.lock:
                        sender['failed'] += 1
                        self.failed_count += 1
                    self.add_log('ERROR', f'[REEL] Send fail @{uname}: {se}')
                    self._reply_by_mode(tid, f'❌ Reel Upload Error: {se}', cmd_msg_obj, main_cl)
        except Exception as e:
            self.add_log('ERROR', f'[REEL] Failed: {e}')
            self._reply_by_mode(tid, f'❌ Reel Error: {e}', cmd_msg_obj, main_cl)
        finally:
            if reel_mp4.exists():
                try:
                    reel_mp4.unlink()
                except Exception:
                    pass

    def _send_profile_dossier(self, target_username, cmd_msg_obj=None):
        responders = self._get_responder_accounts()
        with self.lock:
            tid = self.thread_id
        if not responders or not tid:
            return

        main_cl = responders[0]['cl']
        clean_u = target_username.strip().lstrip('@').lower()
        self.add_log('INFO', f'[PRO] Fetching profile & HD DP for @{clean_u}...')

        uid_tag = uuid.uuid4().hex[:6]
        dp_jpg = BASE_DIR / f'xns_dp_{clean_u}_{uid_tag}.jpg'

        try:
            u_pk, raw_u = self._private_lookup_user(main_cl, clean_u)
            username_str = raw_u.get('username') or clean_u
            self.user_cache[u_pk] = username_str

            hd_pic_url = (
                (raw_u.get('hd_profile_pic_url_info') or {}).get('url')
                or ((raw_u.get('hd_profile_pic_versions') or [{}])[-1]).get('url')
                or raw_u.get('profile_pic_url')
                or ''
            )

            if hd_pic_url:
                try:
                    req = urllib.request.Request(str(hd_pic_url), headers={'User-Agent': 'Mozilla/5.0'})
                    with urllib.request.urlopen(req, timeout=25, context=SSL_CTX) as resp:
                        dp_jpg.write_bytes(resp.read())
                    if dp_jpg.exists() and dp_jpg.stat().st_size > 200:
                        for sender in responders:
                            try:
                                self._send_ig_photo_direct(sender['cl'], tid, dp_jpg)
                                with self.lock:
                                    sender['sent'] += 1
                                    self.sent_count += 1
                            except Exception as pe:
                                self.add_log('WARN', f'[PRO DP] @{sender["username"]}: {pe}')
                except Exception as dpe:
                    self.add_log('WARN', f'[PRO DP] Download error: {dpe}')

            full_name = (raw_u.get('full_name') or 'N/A').strip()
            is_priv = bool(raw_u.get('is_private', False))
            is_ver = bool(raw_u.get('is_verified', False))
            is_biz = bool(raw_u.get('is_business', False))
            followers = int(raw_u.get('follower_count') or 0)
            following = int(raw_u.get('following_count') or 0)
            posts = int(raw_u.get('media_count') or 0)
            bio = (raw_u.get('biography') or 'No Bio').strip()
            ext_url = (raw_u.get('external_url') or '').strip()
            category = (raw_u.get('category') or raw_u.get('category_name') or '').strip()

            joined_raw = raw_u.get('date_joined') or ''
            created_year = str(joined_raw) if joined_raw else self._estimate_ig_creation_year(u_pk)

            privacy_badge = '🔒 PRIVATE' if is_priv else '🌍 PUBLIC'
            verified_badge = '✅ Verified' if is_ver else '❌ Not Verified'
            acc_type = '💼 Business/Creator' if is_biz else '👤 Personal'

            statement_lines = [
                f"🪪 XNS V2 IG — ACCOUNT STATEMENT",
                f"----------------",
                f"• Name: {full_name}",
                f"• Username: @{username_str}",
                f"• User ID: {u_pk}",
                f"• Status: {privacy_badge} | {verified_badge}",
                f"• Type: {acc_type}" + (f" ({category})" if category else ""),
                f"• Created Year: {created_year}",
                f"• Followers: {followers:,} | Following: {following:,}",
                f"• Total Posts: {posts:,}",
                f"• About / Bio:\n{bio}",
            ]
            if ext_url:
                statement_lines.append(f"• Link: {ext_url}")

            self._reply_by_mode(tid, '\n'.join(statement_lines), cmd_msg_obj, main_cl)
            self.add_log('SUCCESS', f'[PRO] Sent DP + Statement for @{username_str}')

        except Exception as e:
            self.add_log('ERROR', f'[PRO] @{clean_u}: {e}')
            self._reply_by_mode(tid, f'❌ Profile Fetch Error (@{clean_u}): {e}', cmd_msg_obj, main_cl)
        finally:
            if dp_jpg.exists():
                try:
                    dp_jpg.unlink()
                except Exception:
                    pass

    def _apply_group_title(self, cl, tid, new_title):
        try:
            if hasattr(cl, 'direct_thread_update_title'):
                cl.direct_thread_update_title(int(tid) if str(tid).isdigit() else tid, new_title)
            else:
                cl.private_request(
                    f'direct_v2/threads/{tid}/update_title/',
                    data={'title': new_title},
                )
            return True, ''
        except Exception as e:
            return False, f'{type(e).__name__}: {e}'

    def set_name_lock(self, new_name, enable=True):
        clean_name = (new_name or '').strip()
        with self.lock:
            if not self.accounts or not self.thread_id:
                return {'ok': False, 'error': 'Pehle "1. PROBE & VERIFY" dabakar IDs aur Group verify karo.'}
            if enable and not clean_name:
                return {'ok': False, 'error': 'Please enter group new name!'}
            cl = self.accounts[0]['cl']
            tid = self.thread_id

        if not enable:
            with self.lock:
                self.name_lock_active = False
            self.add_log('WARN', 'Group Name Lock disabled (!freenc).')
            return {'ok': True}

        ok, err = self._apply_group_title(cl, tid, clean_name)
        if not ok:
            self.add_log('ERROR', f'Group name change failed: {err}')
            return {'ok': False, 'error': f'Group name set nahi ho paya: {err}'}

        with self.lock:
            self.locked_name = clean_name
            self.name_lock_active = True
            self.thread_title = clean_name

        self.add_log('SUCCESS', f'[NC GUARD] Group name set & locked to: "{clean_name}"')
        return {'ok': True}

    def _name_guard_loop(self):
        acc_cursor = 0
        while True:
            time.sleep(1.2)
            with self.lock:
                active = self.name_lock_active
                target_name = self.locked_name
                tid = self.thread_id
                accs = list(self.accounts)

            if not active or not target_name or not tid or not accs:
                continue

            checker = accs[acc_cursor % len(accs)]
            acc_cursor += 1
            cl = checker['cl']
            uname = checker['username']

            try:
                th = cl.direct_thread(tid, amount=1)
                current_title = (th.thread_title or '').strip()
                with self.lock:
                    self.thread_title = current_title

                if current_title != target_name:
                    ok, err = self._apply_group_title(cl, tid, target_name)
                    if ok:
                        with self.lock:
                            self.thread_title = target_name
                            self.nc_reverts += 1
                        self.add_log(
                            'WARN',
                            f'[NC GUARD] "{current_title}" detected -> Reverted back to "{target_name}" via @{uname}'
                        )
                    else:
                        self.add_log('ERROR', f'[NC GUARD] Revert failed via @{uname}: {err}')
            except STOP_EXCEPTIONS as e:
                self.add_log('ERROR', f'[NC GUARD] Rate limit on @{uname}: {type(e).__name__}')
                time.sleep(4)
            except Exception:
                pass

    def _fast_fetch_items(self, cl, tid, limit=8):
        try:
            res = cl.private_request(f'direct_v2/threads/{tid}/', params={'limit': str(limit)})
            thread_data = res.get('thread', {})
            for u in thread_data.get('users', []):
                pk_s = str(u.get('pk', ''))
                un = u.get('username', '')
                if pk_s and un:
                    self.user_cache[pk_s] = un
            items = thread_data.get('items', [])
            out = []
            for it in items:
                iid = str(it.get('item_id', ''))
                if not iid:
                    continue
                rep = it.get('replied_to_message') or {}
                out.append({
                    'id': iid,
                    'user_id': str(it.get('user_id', '')),
                    'text': (it.get('text') or '').strip(),
                    'client_context': str(it.get('client_context', '')),
                    'replied_id': str(rep.get('item_id', '')) if rep else '',
                    'replied_user_id': str(rep.get('user_id', '')) if rep else '',
                    'raw_dict': it,
                })
            return out
        except Exception:
            th = cl.direct_thread(tid, amount=limit)
            for u in (th.users or []):
                self.user_cache[str(u.pk)] = u.username
            out = []
            for m in (th.messages or []):
                mid = str(getattr(m, 'id', ''))
                if not mid:
                    continue
                rep = getattr(m, 'replied_to_message', None)
                out.append({
                    'id': mid,
                    'user_id': str(getattr(m, 'user_id', '')),
                    'text': (getattr(m, 'text', '') or '').strip(),
                    'client_context': str(getattr(m, 'client_context', '')),
                    'replied_id': str(getattr(rep, 'id', '')) if rep else '',
                    'replied_user_id': str(getattr(rep, 'user_id', '')) if rep else '',
                    'raw_msg': m,
                })
            return out

    def _find_ffmpeg(self):
        ff = shutil.which('ffmpeg')
        if ff:
            return ff
        try:
            import imageio_ffmpeg
            return imageio_ffmpeg.get_ffmpeg_exe()
        except Exception:
            return None

    def _convert_audio_to_ig_mp4(self, source_audio, out_mp4):
        ffmpeg_bin = self._find_ffmpeg()
        if not ffmpeg_bin:
            raise RuntimeError(
                'Audio/Voice Note ke liye FFmpeg zaroori hai. CMD mein run karo: pip install imageio-ffmpeg'
            )
        if out_mp4.exists():
            try:
                out_mp4.unlink()
            except Exception:
                pass

        subprocess.run(
            [
                ffmpeg_bin, '-y',
                '-i', str(source_audio),
                '-c:a', 'aac',
                '-b:a', '96k',
                '-ar', '44100',
                '-ac', '1',
                str(out_mp4),
            ],
            check=True,
            capture_output=True,
            timeout=45,
        )
        if not out_mp4.exists() or out_mp4.stat().st_size < 100:
            raise RuntimeError('Converted MP4 audio file empty hai.')
        return out_mp4

    def _build_tts_audio(self, text, lang='hi'):
        clean_text = re.sub(r'[<>]', ' ', text).strip() or 'Namaste'
        uid_tag = uuid.uuid4().hex[:6]
        raw_mp3 = BASE_DIR / f'xns_tts_{uid_tag}.mp3'
        raw_wav = BASE_DIR / f'xns_tts_{uid_tag}.wav'
        final_mp4 = BASE_DIR / f'xns_tts_{uid_tag}.mp4'

        source_audio = None
        engine_label = ''

        try:
            from gtts import gTTS
            tts = gTTS(text=clean_text, lang=lang, slow=False)
            tts.save(str(raw_mp3))
            if raw_mp3.exists() and raw_mp3.stat().st_size > 100:
                source_audio = raw_mp3
                engine_label = f'gTTS ({lang.upper()})'
        except Exception:
            pass

        if source_audio is None:
            try:
                safe_ps_text = clean_text.replace("'", "''")
                ps_script = (
                    "Add-Type -AssemblyName System.Speech; "
                    "$s = New-Object System.Speech.Synthesis.SpeechSynthesizer; "
                    "$hiVoice = $s.GetInstalledVoices() | Where-Object { $_.VoiceInfo.Culture.Name -like 'hi-*' } | Select-Object -First 1; "
                    "if ($hiVoice) { $s.SelectVoice($hiVoice.VoiceInfo.Name); } "
                    f"$s.SetOutputToWaveFile('{str(raw_wav)}'); "
                    f"$s.Speak('{safe_ps_text}'); "
                    "$s.Dispose();"
                )
                subprocess.run(
                    ['powershell', '-NoProfile', '-Command', ps_script],
                    check=True,
                    capture_output=True,
                    timeout=15,
                )
                if raw_wav.exists() and raw_wav.stat().st_size > 100:
                    source_audio = raw_wav
                    engine_label = 'Windows SAPI (HI)'
            except Exception as e:
                raise RuntimeError(f'TTS synthesis failed (install gTTS via "pip install gTTS"): {e}')

        if source_audio is None:
            raise RuntimeError('Hindi TTS audio generate nahi ho paya.')

        try:
            self._convert_audio_to_ig_mp4(source_audio, final_mp4)
        finally:
            for tmp in (raw_mp3, raw_wav):
                if tmp.exists():
                    try:
                        tmp.unlink()
                    except Exception:
                        pass

        approx_ms = max(1400, min(30000, len(clean_text) * 100))
        return final_mp4, approx_ms, f'{engine_label} -> AAC MP4'

    def _send_ig_voice_mp4(self, cl, target_tid, mp4_path, duration_ms):
        tid_str = str(target_tid)
        if hasattr(cl, 'direct_send_voice'):
            return cl.direct_send_voice(mp4_path, thread_ids=[int(tid_str) if tid_str.isdigit() else tid_str])

        upload_id = str(int(time.time() * 1000)) + str(random.randint(100, 999))
        video_data = mp4_path.read_bytes()
        file_len = len(video_data)

        rupload_params = {
            'retry_context': '{"num_step_auto_retry":0,"num_reupload":0,"num_step_manual_retry":0}',
            'media_type': '2',
            'xsharing_user_ids': '[]',
            'upload_id': upload_id,
            'upload_media_duration_ms': str(int(duration_ms)),
            'is_direct_voice': '1',
        }

        waterfall_id = str(uuid.uuid4())
        upload_name = f'{upload_id}_0_{random.randint(1000000000, 9999999999)}'
        headers = {
            'X_FB_VIDEO_WATERFALL_ID': waterfall_id,
            'X-Instagram-Rupload-Params': json.dumps(rupload_params),
            'Offset': '0',
            'X-Entity-Name': upload_name,
            'X-Entity-Length': str(file_len),
            'X-Entity-Type': 'video/mp4',
            'Content-Type': 'application/octet-stream',
        }

        resp = cl.private.post(
            f'https://i.instagram.com/rupload_igvideo/{upload_name}',
            data=video_data,
            headers=headers,
            timeout=45,
        )
        resp.raise_for_status()

        client_ctx = str(uuid.uuid4())
        waveform = json.dumps([round(random.uniform(0.15, 0.95), 2) for _ in range(20)])
        payload = {
            'action': 'send_item',
            'thread_ids': f'[{tid_str}]',
            'client_context': client_ctx,
            'offline_threading_id': client_ctx,
            'upload_id': upload_id,
            'waveform': waveform,
            'waveform_sampling_frequency_hz': '10',
        }
        return cl.private_request('direct_v2/threads/broadcast/share_voice/', data=payload)

    def _send_slide_reply(self, cl, target_tid, msg, target_obj):
        return self._send_direct_raw(cl, target_tid, msg, reply_to_obj=target_obj)

    def _quote_reply_cmd(self, cl, target_tid, text, cmd_msg_obj):
        return self._send_direct_raw(cl, target_tid, text, reply_to_obj=cmd_msg_obj)

    def _reply_by_mode(self, target_tid, text, cmd_msg_obj, fallback_cl=None):
        """Sends reply from active responder(s) based on !eco / !rage / !rotate."""
        responders = self._get_responder_accounts()
        if not responders and fallback_cl is not None:
            return self._quote_reply_cmd(fallback_cl, target_tid, text, cmd_msg_obj)

        results = []
        if len(responders) == 1:
            r_acc = responders[0]
            try:
                res = self._quote_reply_cmd(r_acc['cl'], target_tid, text, cmd_msg_obj)
                with self.lock:
                    r_acc['sent'] += 1
                    self.sent_count += 1
                results.append((r_acc, res))
            except Exception as e:
                with self.lock:
                    r_acc['failed'] += 1
                    self.failed_count += 1
                self.add_log('WARN', f'[REPLY] @{r_acc["username"]}: {e}')
        else:
            def _send_one(acc_obj):
                try:
                    r = self._quote_reply_cmd(acc_obj['cl'], target_tid, text, cmd_msg_obj)
                    with self.lock:
                        acc_obj['sent'] += 1
                        self.sent_count += 1
                    return acc_obj, r
                except Exception as e:
                    with self.lock:
                        acc_obj['failed'] += 1
                        self.failed_count += 1
                    self.add_log('WARN', f'[RAGE REPLY] @{acc_obj["username"]}: {e}')
                    return acc_obj, None

            futs = [self.cmd_pool.submit(_send_one, a) for a in responders]
            for f in futs:
                acc_o, res_o = f.result()
                if res_o is not None:
                    results.append((acc_o, res_o))

        return results[0][1] if results else None

    def _react_to_message(self, cl, target_tid, item_id, emoji, remove=False):
        tid_str = str(target_tid)
        item_str = str(item_id)

        if not remove and hasattr(cl, 'direct_message_react'):
            try:
                return cl.direct_message_react(
                    int(tid_str) if tid_str.isdigit() else tid_str,
                    item_str,
                    emoji,
                )
            except Exception:
                pass

        client_ctx = str(uuid.uuid4())
        payload = {
            'item_id': item_str,
            'node_type': 'item',
            'reaction_type': 'emoji',
            'reaction_status': 'deleted' if remove else 'created',
            'emoji': emoji,
            'thread_ids': f'[{tid_str}]',
            'client_context': client_ctx,
            'offline_threading_id': client_ctx,
            'action': 'send_item',
        }
        return cl.private_request('direct_v2/threads/broadcast/reaction/', data=payload)

    def _react_all_accounts(self, tid, item_id, emoji):
        with self.lock:
            accs = list(self.accounts)
        ok_c = 0
        for acc in accs:
            try:
                self._react_to_message(acc['cl'], tid, item_id, emoji, remove=False)
                ok_c += 1
            except Exception as e:
                self.add_log('WARN', f'[REACT] @{acc["username"]}: {type(e).__name__}')
        return ok_c

    def _send_hindi_tts_task(self, text_to_speak, cmd_msg_obj):
        responders = self._get_responder_accounts()
        with self.lock:
            tid = self.thread_id
        if not responders or not tid:
            return

        try:
            mp4_path, dur_ms, eng_label = self._build_tts_audio(text_to_speak, lang='hi')
            try:
                for sender in responders:
                    try:
                        self._send_ig_voice_mp4(sender['cl'], tid, mp4_path, dur_ms)
                        with self.lock:
                            sender['sent'] += 1
                            self.sent_count += 1
                        self.add_log('SENT', f'[XNS V2 !tts] Sent Hindi VN ({eng_label}) via @{sender["username"]}')
                    except Exception as se:
                        with self.lock:
                            sender['failed'] += 1
                            self.failed_count += 1
                        self.add_log('ERROR', f'[XNS V2 !tts] @{sender["username"]}: {se}')
            finally:
                if mp4_path.exists():
                    try:
                        mp4_path.unlink()
                    except Exception:
                        pass
        except Exception as e:
            self.add_log('ERROR', f'[XNS V2 !tts] Failed: {e}')
            try:
                self._reply_by_mode(tid, f'❌ Hindi TTS Error: {e}', cmd_msg_obj)
            except Exception:
                pass

    def _fetch_and_send_song(self, query_text, requester_user, reply_to_msg=None):
        """Fetches Audio primarily from XNS YOUTUBE API v4.0 (/audio) with X-API-Key, falling back to JioSaavn."""
        uid_tag = uuid.uuid4().hex[:6]
        raw_song = BASE_DIR / f'xns_song_dl_{uid_tag}.mp3'
        song_mp4 = BASE_DIR / f'xns_song_ig_{uid_tag}.mp4'

        title = query_text
        singers = 'YouTube Audio'
        album = 'XNS API v4'
        year = ''
        dur_sec = 180
        downloaded_ok = False

        try:
            self.add_log('INFO', f'[SONG] Searching XNS API v4 /audio for: "{query_text}" (by @{requester_user})')
            yt_audio_api = f'{XYT_API_BASE}/audio?query={urllib.parse.quote(query_text)}'
            adata = self._xyt_api_get_json(yt_audio_api, retries=1, timeout=60)
            if adata.get('ok'):
                title = adata.get('title') or query_text
                singers = adata.get('channel') or adata.get('uploader') or 'YouTube'
                dur_sec = int(adata.get('duration') or 180)
                vid_id = str(adata.get('video_id') or adata.get('id') or '').strip()
                a_candidates = []
                if vid_id:
                    a_candidates.append(f'{XYT_API_BASE}/stream?id={urllib.parse.quote(vid_id)}&type=audio')
                if adata.get('stream_url'):
                    su = str(adata['stream_url']).strip()
                    if su.startswith('/'):
                        su = f'{XYT_API_BASE}{su}'
                    a_candidates.append(su)
                if adata.get('url'):
                    a_candidates.append(str(adata['url']).strip())

                for au in a_candidates:
                    try:
                        self._xyt_stream_to_file(au, raw_song, timeout=90)
                        if raw_song.exists() and raw_song.stat().st_size > 1000:
                            downloaded_ok = True
                            break
                    except Exception:
                        continue
        except Exception as xyt_a_err:
            self.add_log('WARN', f'[SONG] XNS v4 /audio fallback to Saavn: {xyt_a_err}')

        try:
            if not downloaded_ok:
                encoded_q = urllib.parse.quote(query_text)
                api_url = f'{SAAVN_API_BASE}/result/?query={encoded_q}'
                self.add_log('INFO', f'[SONG] Searching JioSaavn API for: "{query_text}" (by @{requester_user})')

                req = urllib.request.Request(api_url, headers={'User-Agent': 'Mozilla/5.0'})
                with urllib.request.urlopen(req, timeout=25, context=SSL_CTX) as resp:
                    raw_json = resp.read().decode('utf-8', errors='replace')
                    data = json.loads(raw_json)

                song_obj = None
                if isinstance(data, list) and data:
                    song_obj = data[0]
                elif isinstance(data, dict):
                    if data.get('url') or data.get('media_url'):
                        song_obj = data
                    elif isinstance(data.get('results'), list) and data['results']:
                        song_obj = data['results'][0]
                    elif isinstance(data.get('songs'), list) and data['songs']:
                        song_obj = data['songs'][0]

                if not song_obj:
                    raise RuntimeError(f'No song found on API for "{query_text}"')

                title = song_obj.get('title') or song_obj.get('song') or query_text
                singers = song_obj.get('singers') or song_obj.get('primary_artists') or 'Unknown Artist'
                album = song_obj.get('album') or ''
                year = song_obj.get('year') or ''
                dur_sec = int(song_obj.get('duration') or 180)
                dl_url = song_obj.get('url') or song_obj.get('media_url') or song_obj.get('download_url')

                if isinstance(dl_url, list) and dl_url:
                    last_item = dl_url[-1]
                    dl_url = last_item.get('link') or last_item.get('url') if isinstance(last_item, dict) else str(last_item)

                if not dl_url:
                    raise RuntimeError(f'Download URL missing in API response for "{title}"')

                dl_url = str(dl_url).strip()
                self.add_log('INFO', f'[SONG] Downloading "{title}" - {singers}...')
                dl_req = urllib.request.Request(dl_url, headers={'User-Agent': 'Mozilla/5.0'})
                with urllib.request.urlopen(dl_req, timeout=45, context=SSL_CTX) as dresp:
                    raw_song.write_bytes(dresp.read())

            if not raw_song.exists() or raw_song.stat().st_size < 1000:
                raise RuntimeError('Downloaded audio file invalid or empty.')

            self._convert_audio_to_ig_mp4(raw_song, song_mp4)

            responders = self._get_responder_accounts()
            with self.lock:
                tid = self.thread_id
            if not responders or not tid:
                return

            mins, secs = divmod(dur_sec, 60)
            yr_tag = f' ({year})' if year else ''
            info_card = (
                f"🎵 {title}{yr_tag}\n"
                f"🎤 {singers}\n"
                f"💿 {album} | ⏱ {mins}:{secs:02d}\n"
                f"⚡ Requested by @{requester_user}"
            ).strip()

            for sender in responders:
                cl = sender['cl']
                uname = sender['username']
                try:
                    self._quote_reply_cmd(cl, tid, info_card, reply_to_msg)
                    self._send_ig_voice_mp4(cl, tid, song_mp4, dur_sec * 1000)
                    with self.lock:
                        sender['sent'] += 1
                        sender['status'] = 'SONG DJ'
                        self.sent_count += 1
                        self.songs_served += 1
                    self.add_log('SENT', f'[SONG] Sent "{title}" ({mins}:{secs:02d}) via @{uname}!')
                except Exception as se:
                    self.add_log('ERROR', f'[SONG] @{uname}: {se}')
        finally:
            for tmp_a in (raw_song, song_mp4):
                if tmp_a.exists():
                    try:
                        tmp_a.unlink()
                    except Exception:
                        pass

    def verify_setup(self, total_agents, sessions, raw_url, selected_mode='normal', admin_user=''):
        with self.lock:
            if self.running:
                return {'ok': False, 'error': 'Pehle running loop ko STOP karo.'}

        clean_mode = str(selected_mode).lower()
        clean_admin = (admin_user or '').strip().lstrip('@').lower()

        if clean_mode == 'userbot' and not clean_admin:
            return {'ok': False, 'error': 'Userbot Mode ke liye Main Admin ka @username daalna zaroori hai!'}

        total_agents = max(1, min(100, int(total_agents)))
        clean_sessions = [s.strip() for s in sessions if s and s.strip()]
        if not clean_sessions:
            return {'ok': False, 'error': 'Kam se kam 1 valid Session ID daalo.'}

        match = re.search(r'https://(?:www\.)?instagram\.com/direct/t/\d+/?', raw_url.strip())
        clean_url = match.group(0) if match else raw_url.strip()
        url = urlsplit(clean_url)
        parts = url.path.strip('/').split('/')
        if (
            url.scheme != 'https'
            or url.netloc.lower() not in ('instagram.com', 'www.instagram.com')
            or len(parts) != 3
            or parts[:2] != ['direct', 't']
            or not parts[2].isdigit()
        ):
            return {'ok': False, 'error': 'Valid Instagram Group URL daalo: https://www.instagram.com/direct/t/THREAD_ID/'}

        verified = []
        seen_pks = set()
        for idx, sess in enumerate(clean_sessions, start=1):
            mask = f'{sess[:6]}...{sess[-4:]}' if len(sess) > 12 else '***'
            try:
                cl = Client()
                cl.request_timeout = 8
                cl.login_by_sessionid(sess)
                info = cl.account_info()
                if info.pk in seen_pks:
                    self.add_log('WARN', f'Account #{idx} (@{info.username}) duplicate skipped')
                    continue
                seen_pks.add(info.pk)
                self.user_cache[str(info.pk)] = info.username
                verified.append({
                    'cl': cl,
                    'username': info.username,
                    'pk': str(info.pk),
                    'mask': mask,
                    'agents': 0,
                    'sent': 0,
                    'failed': 0,
                    'status': 'VERIFIED',
                })
                self.add_log('SUCCESS', f'Verified @{info.username} ({mask})')
            except STOP_EXCEPTIONS as e:
                self.add_log('ERROR', f'Account #{idx} ({mask}) blocked: {type(e).__name__}')
            except Exception as e:
                self.add_log('ERROR', f'Account #{idx} ({mask}) failed: {type(e).__name__}')

        if not verified:
            return {'ok': False, 'error': 'Koi bhi Session ID verify nahi ho paya.'}

        inspector_cl = verified[0]['cl']
        admin_pk_resolved = ''
        if clean_mode == 'userbot':
            try:
                admin_pk_resolved, _ = self._private_lookup_user(inspector_cl, clean_admin)
                self.user_cache[admin_pk_resolved] = clean_admin
                self.add_log('SUCCESS', f'[XNS V2 IG] Admin verified: @{clean_admin} (ID: {admin_pk_resolved})')
            except Exception as e:
                return {'ok': False, 'error': f'Admin @{clean_admin} verify nahi ho paya: {type(e).__name__}'}

        try:
            target_tid_str = parts[2]
            thread_id = ''
            thread_title = ''
            initial_targets = []
            initial_seen = set()

            try:
                thread = inspector_cl.direct_thread(target_tid_str, amount=10)
                if len(thread.users) < 2:
                    return {'ok': False, 'error': f'Group check failed: API returned {len(thread.users)} other users.'}
                thread_id = str(thread.id)
                thread_title = thread.thread_title or f'Group {thread_id}'

                for u in thread.users:
                    self.user_cache[str(u.pk)] = u.username

                for m in (thread.messages or []):
                    if getattr(m, 'id', None):
                        mid = str(m.id)
                        initial_seen.add(mid)
                        uid = str(getattr(m, 'user_id', ''))
                        initial_targets.append({
                            'id': mid,
                            'user_id': uid,
                            'username': self.user_cache.get(uid, uid or 'member'),
                            'text': (getattr(m, 'text', '') or '[media/msg]')[:35],
                            'client_context': str(getattr(m, 'client_context', '')),
                            'raw_msg': m,
                        })
            except Exception:
                # Fallback: Web URL thread ID par 403 aaye toh inbox se group match karo
                inbox_res = inspector_cl.private_request('direct_v2/inbox/', params={'limit': '30', 'thread_message_limit': '10'})
                matched_th = None
                for th in inbox_res.get('inbox', {}).get('threads', []):
                    if str(th.get('thread_id', '')) == target_tid_str or str(th.get('thread_v2_id', '')) == target_tid_str:
                        matched_th = th
                        break
                if not matched_th:
                    raise RuntimeError('Group inbox mein nahi mila (check karo ki bot group mein added hai).')

                thread_id = str(matched_th.get('thread_id'))
                thread_title = (matched_th.get('thread_title') or '').strip() or f'Group {thread_id}'
                for u in matched_th.get('users', []):
                    self.user_cache[str(u.get('pk', ''))] = u.get('username', '')
                for it in matched_th.get('items', []):
                    iid = str(it.get('item_id', ''))
                    if iid:
                        initial_seen.add(iid)
                        uid = str(it.get('user_id', ''))
                        initial_targets.append({
                            'id': iid,
                            'user_id': uid,
                            'username': self.user_cache.get(uid, uid or 'member'),
                            'text': (it.get('text') or '[media/msg]')[:35],
                            'client_context': str(it.get('client_context', '')),
                            'raw_dict': it,
                        })
        except Exception as e:
            return {'ok': False, 'error': f'Group verify error: {type(e).__name__} - {e}'}

        q, r = divmod(total_agents, len(verified))
        workers = []
        for i, acc in enumerate(verified):
            assigned = q + int(i < r)
            acc['agents'] = assigned
            for a_num in range(1, assigned + 1):
                workers.append((i, a_num))

        with self.lock:
            self.accounts = verified
            self.agent_workers = workers
            self.total_agents = total_agents
            self.thread_id = thread_id
            self.thread_title = thread_title
            self.reply_targets = initial_targets
            self.seen_chat_msg_ids = initial_seen
            self.reacted_msg_ids = set()
            self.auto_react_emoji = ''
            self.sent_count = 0
            self.failed_count = 0
            self.wave_count = 0
            self.songs_served = 0
            self.start_ts = time.time()
            if clean_mode == 'userbot':
                self.admin_username = clean_admin
                self.admin_pk = admin_pk_resolved
                self.coadmins = {}
                self.bot_mode = 'eco'
                self.rotate_mode = False
                self.rotate_cursor = 0
                self.last_help_msg = None

        self.add_log(
            'SUCCESS',
            f'Group Ready: "{thread_title}" | {len(verified)} IDs | {len(workers)} Workers'
        )

        if clean_mode in ('song', 'userbot'):
            return self.start_loop(msg='', delay_ms=500, new_group_name='', mode=clean_mode)

        return {'ok': True, 'auto_started': False}

    def start_loop(self, msg, delay_ms, new_group_name='', mode='normal'):
        raw_mode = str(mode).lower()
        selected_mode = raw_mode if raw_mode in ('normal', 'slide', 'tts', 'song', 'userbot') else 'normal'

        with self.lock:
            if self.running:
                return {'ok': False, 'error': 'Loop pehle se chal raha hai.'}
            if not self.accounts or not self.thread_id:
                return {'ok': False, 'error': 'Pehle "1. PROBE & VERIFY" dabakar IDs aur Group verify karo.'}
            if selected_mode not in ('song', 'userbot') and not msg.strip():
                return {'ok': False, 'error': 'Message khali nahi ho sakta.'}
            if selected_mode == 'userbot' and not self.admin_pk:
                return {'ok': False, 'error': 'Pehle Main Admin @username daal kar Probe & Verify karo.'}

        tts_audio_path = None
        tts_dur_ms = 2000
        if selected_mode == 'tts':
            self.add_log('INFO', '[TTS EXE] Synthesizing Hindi TTS voice & encoding AAC .mp4...')
            try:
                tts_audio_path, tts_dur_ms, engine_used = self._build_tts_audio(msg, lang='hi')
                self.add_log('SUCCESS', f'[TTS EXE] Voice Note ready ({engine_used}): {tts_audio_path.name}')
            except Exception as e:
                self.add_log('ERROR', f'[TTS EXE] {e}')
                return {'ok': False, 'error': str(e)}

        with self.lock:
            delay_ms = max(100, min(5000, int(delay_ms)))
            if selected_mode not in ('song', 'userbot') and msg.strip():
                XNS_TXT.write_text(msg, encoding='utf-8')
            self.mode = selected_mode
            self.tts_file_path = tts_audio_path
            self.tts_duration_ms = tts_dur_ms
            self.running = True
            self.stop_event.clear()
            self.task_stop_event.clear()

        if new_group_name and new_group_name.strip():
            self.set_name_lock(new_group_name.strip(), enable=True)

        if selected_mode == 'song':
            self.add_log('SUCCESS', '[SONG MODE] Listener Active! Type "!xnssong <song>" or "!xyt <song>" in group...')
            self.worker_thread = threading.Thread(target=self._run_song_listener, daemon=True)
            self.worker_thread.start()
            return {'ok': True, 'auto_started': True}

        if selected_mode == 'userbot':
            num_pollers = max(8, min(16, self.total_agents))
            self.add_log(
                'SUCCESS',
                f'[XNS V2 IG] Overclocked Engine Online! Admin: @{self.admin_username}. Type !help in chat.'
            )
            self.worker_thread = threading.Thread(
                target=self._spawn_userbot_poll_agents,
                args=(num_pollers,),
                daemon=True,
            )
            self.worker_thread.start()
            return {'ok': True, 'auto_started': True}

        self.add_log(
            'INFO',
            f'Started [{selected_mode.upper()} MODE] ({len(self.agent_workers)} workers @ {delay_ms}ms)'
        )

        if selected_mode == 'slide':
            threading.Thread(target=self._slide_target_harvester, daemon=True).start()

        self.worker_thread = threading.Thread(
            target=self._run_waves,
            args=(msg, delay_ms / 1000.0, selected_mode, tts_audio_path, tts_dur_ms),
            daemon=True,
        )
        self.worker_thread.start()
        return {'ok': True, 'auto_started': False}

    def stop_loop(self):
        self.stop_event.set()
        self.task_stop_event.set()
        with self.lock:
            was_running = self.running
            self.running = False
            self.auto_react_emoji = ''
        if was_running:
            self.add_log('WARN', 'Stopped by user.')
        return {'ok': True}

    def _run_counted_slide(self, slide_text, count):
        accs = self._get_responder_accounts()
        with self.lock:
            tid = self.thread_id
            targets = list(self.reply_targets)

        if not accs or not tid:
            return

        try:
            fresh = self._fast_fetch_items(accs[0]['cl'], tid, limit=15)
            if fresh:
                targets = fresh
        except Exception:
            pass

        self.add_log('INFO', f'[XNS V2 !slide] Sending {count} quoted replies: "{slide_text[:35]}"')
        for i in range(count):
            if self.stop_event.is_set() or self.task_stop_event.is_set():
                break
            acc = accs[i % len(accs)]
            cl = acc['cl']
            uname = acc['username']
            try:
                if targets:
                    chosen = targets[i % len(targets)]
                    self._send_slide_reply(cl, tid, slide_text, chosen)
                else:
                    self._send_direct_raw(cl, tid, slide_text)
                with self.lock:
                    acc['sent'] += 1
                    self.sent_count += 1
                self.add_log('SENT', f'[XNS V2 !slide {i+1}/{count}] @{uname} -> Swiped')
            except STOP_EXCEPTIONS as e:
                with self.lock:
                    acc['failed'] += 1
                    self.failed_count += 1
                self.add_log('ERROR', f'[XNS V2 !slide] Rate limit @{uname}: {type(e).__name__}')
                break
            except Exception as e:
                with self.lock:
                    acc['failed'] += 1
                    self.failed_count += 1
                self.add_log('ERROR', f'[XNS V2 !slide] Fail @{uname}: {e}')
            time.sleep(0.10)

    def _run_counted_loop(self, loop_text, count, cmd_msg_obj=None):
        accs = self._get_responder_accounts()
        with self.lock:
            tid = self.thread_id

        if not accs or not tid:
            return

        self.add_log('INFO', f'[XNS V2 !loop] Sending {count} messages: "{loop_text[:35]}"')
        for i in range(count):
            if self.stop_event.is_set() or self.task_stop_event.is_set():
                break
            acc = accs[i % len(accs)]
            cl = acc['cl']
            uname = acc['username']
            try:
                self._quote_reply_cmd(cl, tid, loop_text, cmd_msg_obj)
                with self.lock:
                    acc['sent'] += 1
                    self.sent_count += 1
                self.add_log('SENT', f'[XNS V2 !loop {i+1}/{count}] @{uname} -> Sent')
            except STOP_EXCEPTIONS as e:
                with self.lock:
                    acc['failed'] += 1
                    self.failed_count += 1
                self.add_log('ERROR', f'[XNS V2 !loop] Rate limit @{uname}: {type(e).__name__}')
                break
            except Exception as e:
                with self.lock:
                    acc['failed'] += 1
                    self.failed_count += 1
                self.add_log('ERROR', f'[XNS V2 !loop] Fail @{uname}: {e}')
            time.sleep(0.10)

    def _run_poll_blast(self, question, opt_count, send_count, cmd_msg_obj=None):
        accs = self._get_responder_accounts()
        with self.lock:
            tid = self.thread_id

        if not accs or not tid:
            return

        opt_count = max(2, min(10, int(opt_count)))
        send_count = max(1, min(100, int(send_count)))
        options_list = [f'Option {k}' for k in range(1, opt_count + 1)]

        self.add_log('INFO', f'[XNS V2 !poll] "{question}" ({opt_count} opts) x {send_count} times')

        for i in range(send_count):
            if self.stop_event.is_set() or self.task_stop_event.is_set():
                break
            acc = accs[i % len(accs)]
            cl = acc['cl']
            uname = acc['username']
            try:
                sent_native = False
                try:
                    c_ctx = str(uuid.uuid4())
                    poll_payload = {
                        'action': 'send_item',
                        'thread_ids': f'[{tid}]',
                        'client_context': c_ctx,
                        'offline_threading_id': c_ctx,
                        'question': question,
                        'options': json.dumps(options_list),
                    }
                    cl.private_request('direct_v2/threads/broadcast/poll/', data=poll_payload)
                    sent_native = True
                except Exception:
                    sent_native = False

                if not sent_native:
                    opts_lines = '\n'.join([f'  {idx}. {opt}' for idx, opt in enumerate(options_list, start=1)])
                    poll_card = f"📊 POLL #{i+1}: {question}\n{opts_lines}"
                    self._quote_reply_cmd(cl, tid, poll_card, cmd_msg_obj)

                with self.lock:
                    acc['sent'] += 1
                    self.sent_count += 1
                self.add_log('SENT', f'[XNS V2 !poll {i+1}/{send_count}] @{uname} -> Sent')
            except STOP_EXCEPTIONS as e:
                with self.lock:
                    acc['failed'] += 1
                    self.failed_count += 1
                self.add_log('ERROR', f'[XNS V2 !poll] Rate limit @{uname}: {type(e).__name__}')
                break
            except Exception as e:
                with self.lock:
                    acc['failed'] += 1
                    self.failed_count += 1
                self.add_log('ERROR', f'[XNS V2 !poll] Fail @{uname}: {e}')
            time.sleep(0.10)

    def _fetch_all_group_chats(self, cl):
        gc_list = []
        try:
            res = cl.private_request('direct_v2/inbox/', params={'limit': '30', 'thread_message_limit': '1'})
            threads = res.get('inbox', {}).get('threads', [])
            for th in threads:
                users = th.get('users', [])
                if th.get('is_group') or len(users) >= 2:
                    t_id = str(th.get('thread_id', ''))
                    t_title = (th.get('thread_title') or '').strip()
                    if not t_title:
                        names = [u.get('username', '') for u in users[:3] if u.get('username')]
                        t_title = ', '.join(names) if names else f'Group {t_id}'
                    if t_id:
                        gc_list.append({'id': t_id, 'title': t_title, 'members': len(users) + 1})
        except Exception:
            threads = cl.direct_threads(amount=25)
            for th in threads:
                if getattr(th, 'is_group', False) or len(getattr(th, 'users', [])) >= 2:
                    t_id = str(th.id)
                    t_title = (th.thread_title or '').strip() or f'Group {t_id}'
                    gc_list.append({'id': t_id, 'title': t_title, 'members': len(th.users) + 1})

        with self.lock:
            self.cached_gcs = gc_list
        return gc_list

    def _dispatch_userbot_command(self, m_item, sender_pk, sender_name, cl, tid, adm_pk, adm_user, items_snapshot, authorized_pks):
        mid = m_item['id']
        raw_text = m_item['text']
        lower_cmd = raw_text.lower()

        self.add_log('INFO', f'[CMD] @{sender_name}: {raw_text}')

        # 1. !co @user (Main Admin only)
        if lower_cmd.startswith('!co '):
            if sender_pk != adm_pk:
                self._reply_by_mode(tid, '❌ Only Main Admin can add Co-Admins.', m_item, cl)
                return
            target_u = raw_text[4:].strip().lstrip('@').lower()
            if not target_u:
                self._reply_by_mode(tid, '⚠️ Usage: !co @username', m_item, cl)
                return
            try:
                u_pk, _ = self._private_lookup_user(cl, target_u)
                self.user_cache[u_pk] = target_u
                with self.lock:
                    self.coadmins[u_pk] = target_u
                self._reply_by_mode(tid, f'✅ @{target_u} added as Co-Admin!', m_item, cl)
                self.add_log('SUCCESS', f'[XNS V2 IG] Added Co-Admin @{target_u} ({u_pk})')
            except Exception as e:
                self._reply_by_mode(tid, f'❌ Could not find @{target_u}: {type(e).__name__}', m_item, cl)

        # 2. !deco @user (Main Admin only)
        elif lower_cmd.startswith('!deco '):
            if sender_pk != adm_pk:
                self._reply_by_mode(tid, '❌ Only Main Admin can remove Co-Admins.', m_item, cl)
                return
            target_u = raw_text[6:].strip().lstrip('@').lower()
            if not target_u:
                self._reply_by_mode(tid, '⚠️ Usage: !deco @username', m_item, cl)
                return
            removed_pk = None
            with self.lock:
                for pk_k, uname_v in list(self.coadmins.items()):
                    if uname_v.lower() == target_u:
                        removed_pk = pk_k
                        del self.coadmins[pk_k]
                        break
            if removed_pk:
                self._reply_by_mode(tid, f'🗑️ @{target_u} removed from Co-Admin role.', m_item, cl)
                self.add_log('WARN', f'[XNS V2 IG] Removed Co-Admin @{target_u}')
            else:
                self._reply_by_mode(tid, f'⚠️ @{target_u} is not in Co-Admin list.', m_item, cl)

        # 3. !gcs
        elif lower_cmd == '!gcs':
            gcs = self._fetch_all_group_chats(cl)
            if not gcs:
                self._reply_by_mode(tid, '❌ Koi bhi Group Chat nahi mila.', m_item, cl)
                return
            lines = ["📂 XNS V2 IG — ALL GROUP CHATS", "----------------"]
            for idx, g in enumerate(gcs, start=1):
                active_tag = " [ACTIVE]" if g['id'] == tid else ""
                lines.append(f"{idx}. {g['title']} ({g['members']}m){active_tag}")
            lines.append("\nUse !active <num> to switch GC")
            self._reply_by_mode(tid, '\n'.join(lines), m_item, cl)

        # 4. !active <gc num>
        elif lower_cmd.startswith('!active '):
            num_raw = raw_text[8:].strip()
            if not num_raw.isdigit():
                self._reply_by_mode(tid, '⚠️ Usage: !active <gc number from !gcs>', m_item, cl)
                return
            gc_idx = int(num_raw) - 1
            with self.lock:
                gcs = list(self.cached_gcs)
            if not gcs:
                gcs = self._fetch_all_group_chats(cl)
            if gc_idx < 0 or gc_idx >= len(gcs):
                self._reply_by_mode(tid, f'❌ Invalid GC number! 1 se {len(gcs)} ke beech daalo.', m_item, cl)
                return

            chosen_gc = gcs[gc_idx]
            new_tid = chosen_gc['id']
            new_title = chosen_gc['title']

            if new_tid == tid:
                self._reply_by_mode(tid, f'ℹ️ Bot pehle se "{new_title}" mein active hai.', m_item, cl)
                return

            new_seen = set()
            try:
                old_items = self._fast_fetch_items(cl, new_tid, limit=10)
                for it in old_items:
                    new_seen.add(it['id'])
            except Exception:
                pass

            self._reply_by_mode(tid, f'🔄 Switching GC -> "{new_title}"... Purana GC chhod diya!', m_item, cl)
            with self.lock:
                self.thread_id = new_tid
                self.thread_title = new_title
                self.seen_chat_msg_ids = new_seen
                self.reply_targets = []
                self.last_help_msg = None

            self.add_log('SUCCESS', f'[XNS V2 IG] Switched Active GC to "{new_title}" ({new_tid})')
            try:
                self._reply_by_mode(new_tid, f'⚡ XNS V2 IG Active Here!\n📂 GC: {new_title}\n⚙️ Mode: {self.bot_mode.upper()}', None, cl)
            except Exception:
                pass

        # 5. !ses <session_id>
        elif lower_cmd.startswith('!ses '):
            if sender_pk != adm_pk:
                self._reply_by_mode(tid, '❌ Only Main Admin can add new bot sessions.', m_item, cl)
                return
            new_sess = raw_text[5:].strip()
            if not new_sess:
                self._reply_by_mode(tid, '⚠️ Usage: !ses <session_id>', m_item, cl)
                return
            mask = f'{new_sess[:6]}...{new_sess[-4:]}' if len(new_sess) > 12 else '***'
            try:
                new_cl = Client()
                new_cl.request_timeout = 8
                new_cl.login_by_sessionid(new_sess)
                info = new_cl.account_info()
                new_pk = str(info.pk)
                with self.lock:
                    if any(a['pk'] == new_pk for a in self.accounts):
                        self._reply_by_mode(tid, f'⚠️ @{info.username} pehle se active hai!', m_item, cl)
                        return
                    self.user_cache[new_pk] = info.username
                    self.accounts.append({
                        'cl': new_cl,
                        'username': info.username,
                        'pk': new_pk,
                        'mask': mask,
                        'agents': 1,
                        'sent': 0,
                        'failed': 0,
                        'status': 'VERIFIED',
                    })
                    total_bots = len(self.accounts)
                    cur_bmode = self.bot_mode

                self.add_log('SUCCESS', f'[XNS V2 IG] Live Session Added: @{info.username} (Total Bots: {total_bots})')
                self._reply_by_mode(
                    tid,
                    f'✅ New Bot Connected: @{info.username}\n🤖 Total Active Bots: {total_bots}\n⚙️ Current Mode: {cur_bmode.upper()}',
                    m_item,
                    cl
                )
            except Exception as e:
                self._reply_by_mode(tid, f'❌ Session Login Failed: {type(e).__name__}', m_item, cl)

        # 6. !showbots
        elif lower_cmd == '!showbots':
            with self.lock:
                accs = list(self.accounts)
            if not accs:
                self._reply_by_mode(tid, '❌ Koi bhi bot session connected nahi hai.', m_item, cl)
                return
            lines = ["🤖 XNS V2 IG — CONNECTED BOTS", "----------------"]
            for idx, a in enumerate(accs, start=1):
                role_tag = " [MAIN]" if idx == 1 else ""
                lines.append(f"{idx}. @{a['username']}{role_tag}")
            self._reply_by_mode(tid, '\n'.join(lines), m_item, cl)

        # 7. !delbot @user
        elif lower_cmd.startswith('!delbot'):
            if sender_pk != adm_pk:
                self._reply_by_mode(tid, '❌ Only Main Admin can remove bot sessions.', m_item, cl)
                return
            target_arg = raw_text[7:].strip()
            if not target_arg:
                self._reply_by_mode(tid, '⚠️ Usage: !delbot @username (ya number)', m_item, cl)
                return
            with self.lock:
                if len(self.accounts) <= 1:
                    self._reply_by_mode(tid, '❌ Kam se kam 1 bot session active rehna zaroori hai!', m_item, cl)
                    return
            found_acc, found_idx = self._find_bot_account(target_arg)
            if not found_acc:
                self._reply_by_mode(tid, f'⚠️ Bot "{target_arg}" connected list mein nahi mila.', m_item, cl)
                return
            with self.lock:
                removed = self.accounts.pop(found_idx)
                rem_count = len(self.accounts)
            self.add_log('WARN', f'[XNS V2 IG] Disconnected Bot @{removed["username"]}')
            self._reply_by_mode(
                tid,
                f'🗑️ Removed Bot: @{removed["username"]}\n🤖 Remaining Active Bots: {rem_count}',
                m_item,
                cl
            )

        # 8. !mainbot @user
        elif lower_cmd.startswith('!mainbot'):
            if sender_pk != adm_pk:
                self._reply_by_mode(tid, '❌ Only Main Admin can switch Main Bot.', m_item, cl)
                return
            target_arg = raw_text[8:].strip()
            if not target_arg:
                self._reply_by_mode(tid, '⚠️ Usage: !mainbot @username (ya number)', m_item, cl)
                return
            found_acc, found_idx = self._find_bot_account(target_arg)
            if not found_acc:
                self._reply_by_mode(tid, f'⚠️ Bot "{target_arg}" connected list mein nahi mila.', m_item, cl)
                return
            with self.lock:
                promoted = self.accounts.pop(found_idx)
                self.accounts.insert(0, promoted)
            self.add_log('SUCCESS', f'[XNS V2 IG] Main Bot switched to @{promoted["username"]}')
            self._reply_by_mode(
                tid,
                f'👑 Main Bot Switched -> @{promoted["username"]}\nAb !eco aur !clone isi bot par chalenge!',
                m_item,
                cl
            )

        # 9. !botstat
        elif lower_cmd == '!botstat':
            with self.lock:
                accs = list(self.accounts)
                b_mode = self.bot_mode.upper()
                rot_st = 'ON' if self.rotate_mode else 'OFF'
            lines = [f"📊 XNS V2 IG — BOT STATS ({b_mode} | ROTATE:{rot_st})", "----------------"]
            for idx, a in enumerate(accs, start=1):
                st = a['status']
                if st.startswith('STOP'):
                    st_label = 'Rate Limited'
                    icon = '🟡'
                elif st.startswith('ERR'):
                    st_label = 'Session Expired / Error'
                    icon = '🔴'
                else:
                    st_label = 'Active'
                    icon = '🟢'
                crown = '👑 ' if idx == 1 else ''
                lines.append(f"{idx}. {icon} {crown}@{a['username']} | {st_label} | Sent:{a['sent']} Fail:{a['failed']}")
            self._reply_by_mode(tid, '\n'.join(lines), m_item, cl)

        # 10. !rotate on/off
        elif lower_cmd.startswith('!rotate'):
            arg = raw_text[7:].strip().lower()
            if arg == 'on':
                with self.lock:
                    self.rotate_mode = True
                self._reply_by_mode(tid, '🔄 Rotate Mode ON — !eco mein har reply par bots turn-by-turn rotate honge.', m_item, cl)
            elif arg == 'off':
                with self.lock:
                    self.rotate_mode = False
                self._reply_by_mode(tid, '⏹️ Rotate Mode OFF — Sirf Main Bot reply dega.', m_item, cl)
            else:
                with self.lock:
                    cur = 'ON' if self.rotate_mode else 'OFF'
                self._reply_by_mode(tid, f'ℹ️ Rotate Mode currently {cur}. Use: !rotate on / !rotate off', m_item, cl)

        # 11. !say @bot <msg>
        elif lower_cmd.startswith('!say '):
            parts_s = raw_text[5:].strip().split(maxsplit=1)
            if len(parts_s) < 2 or not parts_s[1].strip():
                self._reply_by_mode(tid, '⚠️ Usage: !say @bot <message>', m_item, cl)
                return
            bot_ident, say_msg = parts_s[0], parts_s[1].strip()
            target_bot, _ = self._find_bot_account(bot_ident)
            if not target_bot:
                self._reply_by_mode(tid, f'⚠️ Bot "{bot_ident}" connected nahi hai (!showbots dekho).', m_item, cl)
                return
            try:
                self._quote_reply_cmd(target_bot['cl'], tid, say_msg, m_item)
                with self.lock:
                    target_bot['sent'] += 1
                    self.sent_count += 1
            except Exception as e:
                self._reply_by_mode(tid, f'❌ @{target_bot["username"]} send fail: {e}', m_item, cl)

        # 12. !autoreply <trigger> | <response>
        elif lower_cmd.startswith('!autoreply '):
            body = raw_text[11:].strip()
            if '|' not in body:
                self._reply_by_mode(tid, '⚠️ Usage: !autoreply <trigger> | <response>', m_item, cl)
                return
            trig, resp_txt = body.split('|', 1)
            trig_clean = trig.strip().lower()
            resp_clean = resp_txt.strip()
            if not trig_clean or not resp_clean:
                self._reply_by_mode(tid, '⚠️ Trigger aur Response dono likhna zaroori hai.', m_item, cl)
                return
            with self.lock:
                self.auto_replies[trig_clean] = resp_clean
            self._reply_by_mode(tid, f'✅ Auto-Reply Set:\nTrigger: "{trig_clean}"\nReply: "{resp_clean}"', m_item, cl)

        # 13. !delreply <trigger>
        elif lower_cmd.startswith('!delreply '):
            trig_clean = raw_text[10:].strip().lower()
            if not trig_clean:
                self._reply_by_mode(tid, '⚠️ Usage: !delreply <trigger>', m_item, cl)
                return
            with self.lock:
                existed = trig_clean in self.auto_replies
                if existed:
                    del self.auto_replies[trig_clean]
            if existed:
                self._reply_by_mode(tid, f'🗑️ Auto-Reply "{trig_clean}" deleted!', m_item, cl)
            else:
                self._reply_by_mode(tid, f'⚠️ Trigger "{trig_clean}" nahi mila.', m_item, cl)

        # 14. !listreplies
        elif lower_cmd == '!listreplies':
            with self.lock:
                ar_items = list(self.auto_replies.items())
            if not ar_items:
                self._reply_by_mode(tid, 'ℹ️ Abhi koi Auto-Reply set nahi hai (!autoreply <word> | <reply>).', m_item, cl)
                return
            lines = ["💬 XNS V2 IG — AUTO REPLIES", "----------------"]
            for idx, (k, v) in enumerate(ar_items, start=1):
                lines.append(f"{idx}. {k} -> {v}")
            self._reply_by_mode(tid, '\n'.join(lines), m_item, cl)

        # 15. !clone @user
        elif lower_cmd.startswith('!clone '):
            target_u = raw_text[7:].strip().lstrip('@')
            if not target_u:
                self._reply_by_mode(tid, '⚠️ Usage: !clone @username', m_item, cl)
                return
            try:
                ok, cloned_name = self._clone_user_onto_bots(target_u, all_bots=False)
                if ok:
                    self._reply_by_mode(tid, f'🎭 Cloned @{target_u} ({cloned_name}) onto Main Bot! Use !res to reset.', m_item, cl)
            except Exception as e:
                self._reply_by_mode(tid, f'❌ Clone Failed (@{target_u}): {e}', m_item, cl)

        # 16. !res
        elif lower_cmd == '!res' or lower_cmd.startswith('!res '):
            bot_arg = raw_text[4:].strip()
            ok, msg_res = self._reset_bots_profile(specific_bot_ident=bot_arg, all_bots=False)
            if ok:
                self._reply_by_mode(tid, f'♻️ Original Profile Restored: {msg_res}', m_item, cl)
            else:
                self._reply_by_mode(tid, f'⚠️ {msg_res}', m_item, cl)

        # 17. !cloneall @user
        elif lower_cmd.startswith('!cloneall '):
            target_u = raw_text[10:].strip().lstrip('@')
            if not target_u:
                self._reply_by_mode(tid, '⚠️ Usage: !cloneall @username', m_item, cl)
                return
            try:
                ok, cloned_name = self._clone_user_onto_bots(target_u, all_bots=True)
                if ok:
                    with self.lock:
                        b_cnt = len(self.accounts)
                    self._reply_by_mode(tid, f'🎭 Cloned @{target_u} ({cloned_name}) onto ALL {b_cnt} Bots! Use !resall to reset.', m_item, cl)
            except Exception as e:
                self._reply_by_mode(tid, f'❌ CloneAll Failed (@{target_u}): {e}', m_item, cl)

        # 18. !resall
        elif lower_cmd == '!resall':
            ok, msg_res = self._reset_bots_profile(all_bots=True)
            if ok:
                self._reply_by_mode(tid, f'♻️ Restored Original Profiles for: {msg_res}', m_item, cl)
            else:
                self._reply_by_mode(tid, f'⚠️ {msg_res}', m_item, cl)

        # 19. !eco
        elif lower_cmd == '!eco':
            with self.lock:
                self.bot_mode = 'eco'
                main_u = self.accounts[0]['username'] if self.accounts else 'Main Bot'
            self.add_log('INFO', f'[XNS V2 IG] Mode switched to !ECO (@{main_u})')
            self._reply_by_mode(tid, f'🌿 ECO MODE ON — Sirf Main Bot (@{main_u}) reply karega.', m_item, cl)

        # 20. !rage
        elif lower_cmd == '!rage':
            with self.lock:
                self.bot_mode = 'rage'
                bot_cnt = len(self.accounts)
            self.add_log('WARN', f'[XNS V2 IG] Mode switched to !RAGE (All {bot_cnt} bots)')
            self._reply_by_mode(tid, f'🔥 RAGE MODE ON — Ab saare {bot_cnt} bots reply aur task karenge!', m_item, cl)

        # 21. !tts <text>
        elif lower_cmd.startswith('!tts '):
            tts_text = raw_text[5:].strip()
            if not tts_text:
                self._reply_by_mode(tid, '⚠️ Usage: !tts <hindi/hinglish text>', m_item, cl)
                return
            self._send_hindi_tts_task(tts_text, m_item)

        # 22. !ncp <group name>
        elif lower_cmd.startswith('!ncp '):
            new_gc_name = raw_text[5:].strip()
            if not new_gc_name:
                self._reply_by_mode(tid, '⚠️ Usage: !ncp <group name>', m_item, cl)
                return
            res = self.set_name_lock(new_gc_name, enable=True)
            if res.get('ok'):
                self._reply_by_mode(
                    tid,
                    f'🔒 NC Guard Locked: "{new_gc_name}"\nAuto-revert active until !freenc',
                    m_item,
                    cl
                )
            else:
                self._reply_by_mode(tid, f'❌ NC Lock Failed: {res.get("error")}', m_item, cl)

        # 23. !freenc
        elif lower_cmd == '!freenc':
            self.set_name_lock('', enable=False)
            self._reply_by_mode(tid, '🔓 NC Guard Unlocked! Group name is now free.', m_item, cl)

        # 24. !poll
        elif lower_cmd.startswith('!poll '):
            body = raw_text[6:].strip()
            parts_p = [p.strip() for p in body.split('!')]
            if len(parts_p) >= 3 and parts_p[0]:
                q_text = parts_p[0]
                try:
                    opt_cnt = int(parts_p[1])
                    snd_cnt = int(parts_p[2])
                except ValueError:
                    self._reply_by_mode(tid, '⚠️ Usage: !poll <question> ! <options> ! <count>', m_item, cl)
                    return
            elif len(parts_p) == 2 and parts_p[0]:
                q_text = parts_p[0]
                opt_cnt = 2
                try:
                    snd_cnt = int(parts_p[1])
                except ValueError:
                    self._reply_by_mode(tid, '⚠️ Usage: !poll <question> ! <options> ! <count>', m_item, cl)
                    return
            else:
                self._reply_by_mode(tid, '⚠️ Usage: !poll <question> ! <options> ! <count>', m_item, cl)
                return

            self.task_stop_event.clear()
            self._run_poll_blast(q_text, opt_cnt, snd_cnt, m_item)

        # 25. !listadmins
        elif lower_cmd == '!listadmins':
            with self.lock:
                co_list = list(self.coadmins.values())
            co_str = ', '.join(f'@{u}' for u in co_list) if co_list else 'None'
            msg_out = (
                f"👑 XNS V2 IG ADMINS\n"
                f"• Main Admin: @{adm_user}\n"
                f"• Co-Admins ({len(co_list)}): {co_str}"
            )
            self._reply_by_mode(tid, msg_out, m_item, cl)

        # 26. !ping
        elif lower_cmd == '!ping':
            lat_ms = random.randint(4, 12)
            self._reply_by_mode(tid, f'🏓 Pong! XNS V2 IG Online | Response: {lat_ms}ms', m_item, cl)

        # 27. !status
        elif lower_cmd == '!status':
            with self.lock:
                s_sent = self.sent_count
                s_fail = self.failed_count
                s_ids = len(self.accounts)
                b_mode = self.bot_mode.upper()
                rot_st = 'ON' if self.rotate_mode else 'OFF'
                nc_st = f'LOCKED ({self.locked_name})' if self.name_lock_active else 'OFF'
                react_st = self.auto_react_emoji if self.auto_react_emoji else 'OFF'
                up_sec = int(time.time() - self.start_ts)
            mins, secs = divmod(up_sec, 60)
            status_msg = (
                f"📊 XNS V2 IG STATUS\n"
                f"• Mode: {b_mode} (Rotate: {rot_st})\n"
                f"• Active Bots: {s_ids}\n"
                f"• Sent: {s_sent} | Failed: {s_fail}\n"
                f"• Auto-React: {react_st}\n"
                f"• NC Guard: {nc_st}\n"
                f"• Uptime: {mins}m {secs}s"
            )
            self._reply_by_mode(tid, status_msg, m_item, cl)

        # 28. !health
        elif lower_cmd == '!health':
            with self.lock:
                acc_snap = [
                    (a['username'], a['status'], a['sent'], a['failed'])
                    for a in self.accounts
                ]
            lines = ["🩺 XNS V2 IG HEALTH"]
            for u, st, ok_c, fl_c in acc_snap:
                icon = '🟢' if not (st.startswith('STOP') or st.startswith('ERR')) else '🔴'
                lines.append(f"{icon} @{u} | {st} | Sent:{ok_c} Fail:{fl_c}")
            self._reply_by_mode(tid, '\n'.join(lines), m_item, cl)

        # 29. !xsong <song name>
        elif lower_cmd.startswith('!xsong'):
            song_q = raw_text[6:].strip()
            if not song_q:
                self._reply_by_mode(tid, '⚠️ Usage: !xsong <song name>', m_item, cl)
            else:
                self._safe_song_task(song_q, sender_name, cl, tid, m_item)

        # 29b. !xyt <song name>
        elif lower_cmd.startswith('!xyt'):
            yt_q = raw_text[4:].strip()
            if not yt_q:
                self._reply_by_mode(tid, '⚠️ Usage: !xyt <song name>', m_item, cl)
            else:
                self._download_and_send_xyt(yt_q, sender_name, m_item)

        # 30. !reel <link>
        elif lower_cmd.startswith('!reel'):
            reel_link = raw_text[5:].strip()
            if not reel_link or 'instagram.com/' not in reel_link:
                self._reply_by_mode(tid, '⚠️ Usage: !reel <instagram reel link>', m_item, cl)
                return
            self._download_and_send_reel(reel_link, sender_name, m_item)

        # 31. !pro @user
        elif lower_cmd.startswith('!pro'):
            target_u = raw_text[4:].strip().lstrip('@')
            if not target_u:
                self._reply_by_mode(tid, '⚠️ Usage: !pro @username', m_item, cl)
                return
            self._send_profile_dossier(target_u, m_item)

        # 32. !slide <text> | <count>
        elif lower_cmd.startswith('!slide '):
            body = raw_text[7:].strip()
            if '|' not in body:
                self._reply_by_mode(tid, '⚠️ Usage: !slide <text> | <count>', m_item, cl)
                return
            s_text, s_cnt_raw = body.rsplit('|', 1)
            s_text = s_text.strip()
            try:
                s_cnt = max(1, min(200, int(s_cnt_raw.strip())))
            except ValueError:
                self._reply_by_mode(tid, '⚠️ Count number hona chahiye (e.g. !slide hello | 10)', m_item, cl)
                return
            if not s_text:
                self._reply_by_mode(tid, '⚠️ Slide text khali nahi ho sakta.', m_item, cl)
                return
            self.task_stop_event.clear()
            self._run_counted_slide(s_text, s_cnt)

        # 33. !loop <msg> | <count>
        elif lower_cmd.startswith('!loop '):
            body = raw_text[6:].strip()
            if '|' not in body:
                self._reply_by_mode(tid, '⚠️ Usage: !loop <msg> | <count>', m_item, cl)
                return
            l_text, l_cnt_raw = body.rsplit('|', 1)
            l_text = l_text.strip()
            try:
                l_cnt = max(1, min(200, int(l_cnt_raw.strip())))
            except ValueError:
                self._reply_by_mode(tid, '⚠️ Count number hona chahiye (e.g. !loop hi | 10)', m_item, cl)
                return
            if not l_text:
                self._reply_by_mode(tid, '⚠️ Message khali nahi ho sakta.', m_item, cl)
                return
            self.task_stop_event.clear()
            self._run_counted_loop(l_text, l_cnt, m_item)

        # 34. !reactall <emoji> or !react <emoji>
        elif lower_cmd.startswith('!reactall') or lower_cmd.startswith('!react'):
            parts_r = raw_text.split(maxsplit=1)
            emoji = parts_r[1].strip().split()[0] if len(parts_r) > 1 and parts_r[1].strip() else '❤️'

            with self.lock:
                self.auto_react_emoji = emoji

            target_item_id = None
            if m_item.get('replied_id') and m_item.get('replied_user_id') in authorized_pks:
                target_item_id = m_item['replied_id']

            if not target_item_id:
                for cand in items_snapshot:
                    if cand['user_id'] in authorized_pks and cand['id'] != mid:
                        target_item_id = cand['id']
                        break
            if not target_item_id:
                target_item_id = mid

            with self.lock:
                self.reacted_msg_ids.add(target_item_id)
                self.reacted_msg_ids.add(mid)

            ok_react = self._react_all_accounts(tid, target_item_id, emoji)
            self.add_log('SENT', f'[REACT ON] Auto-React "{emoji}" active ({ok_react} IDs) until !sall / !stopreact')
            self._reply_by_mode(
                tid,
                f'⚡ All Bots React {emoji} ON!\nUse !sall or !stopreact to stop.',
                m_item,
                cl
            )

        # 35. !sall or !stopreact
        elif lower_cmd in ('!sall', '!stopreact'):
            with self.lock:
                prev_emoji = self.auto_react_emoji
                self.auto_react_emoji = ''
            self.add_log('WARN', '[REACT OFF] All bots reaction stopped')
            if prev_emoji:
                self._reply_by_mode(tid, f'🛑 All Bots React ({prev_emoji}) Stopped!', m_item, cl)
            else:
                self._reply_by_mode(tid, '🛑 Auto-React is already OFF.', m_item, cl)

        # 36. !stop
        elif lower_cmd == '!stop':
            self.task_stop_event.set()
            self._reply_by_mode(tid, '⏹️ Active blast task stopped.', m_item, cl)

        # 37. !help
        elif lower_cmd == '!help':
            help_txt = self._get_help_page_text(1)
            with self.lock:
                main_acc = self.accounts[0] if self.accounts else None
            main_cl = main_acc['cl'] if main_acc else cl
            main_pk = main_acc['pk'] if main_acc else ''

            sent_info = self._send_direct_raw(main_cl, tid, help_txt, reply_to_obj=m_item)
            sent_id = sent_info.get('item_id', '')
            sent_ctx = sent_info.get('client_context', '')

            if not sent_id and main_pk:
                sent_id = self._resolve_latest_self_item_id(main_cl, tid, main_pk, sent_ctx)

            with self.lock:
                self.last_help_msg = {
                    'item_id': sent_id,
                    'client_context': sent_ctx,
                    'tid': tid,
                }
            self.add_log('INFO', f'[HELP] Page 1 sent (item_id: {sent_id or "pending"})')

        # 38. !p <page>
        elif lower_cmd.startswith('!p'):
            p_raw = raw_text[2:].strip().split()
            if not p_raw or not p_raw[0].isdigit():
                return
            page_num = int(p_raw[0])
            new_help_txt = self._get_help_page_text(page_num)

            with self.lock:
                help_ref = dict(self.last_help_msg) if self.last_help_msg else None
                main_acc = self.accounts[0] if self.accounts else None
            main_cl = main_acc['cl'] if main_acc else cl
            main_pk = main_acc['pk'] if main_acc else ''

            target_help_id = ''
            if help_ref and help_ref.get('tid') == tid:
                target_help_id = help_ref.get('item_id', '')
                if not target_help_id and main_pk:
                    target_help_id = self._resolve_latest_self_item_id(
                        main_cl, tid, main_pk, help_ref.get('client_context', '')
                    )

            edited = False
            if target_help_id:
                edited = self._edit_direct_message(main_cl, tid, target_help_id, new_help_txt)

            if edited:
                self.add_log('SUCCESS', f'[HELP EDIT] Edited same help message -> Page {page_num}')
            else:
                if target_help_id:
                    try:
                        main_cl.private_request(f'direct_v2/threads/{tid}/items/{target_help_id}/delete/', data={})
                    except Exception:
                        pass
                sent_info = self._send_direct_raw(main_cl, tid, new_help_txt, reply_to_obj=m_item)
                new_id = sent_info.get('item_id', '') or (
                    self._resolve_latest_self_item_id(main_cl, tid, main_pk, sent_info.get('client_context', '')) if main_pk else ''
                )
                with self.lock:
                    self.last_help_msg = {
                        'item_id': new_id,
                        'client_context': sent_info.get('client_context', ''),
                        'tid': tid,
                    }

    def _single_poll_agent_worker(self, agent_id, start_delay):
        """Overclocked staggered polling worker for instantaneous command & auto-reply capture."""
        if start_delay > 0:
            self.stop_event.wait(timeout=start_delay)

        cursor = agent_id
        while not self.stop_event.is_set():
            with self.lock:
                accs = list(self.accounts)
                tid = self.thread_id
                adm_pk = self.admin_pk
                adm_user = self.admin_username
                coadm_map = dict(self.coadmins)
                react_emoji = self.auto_react_emoji
                ar_map = dict(self.auto_replies)
                bot_pks = {a['pk'] for a in accs}

            if not accs or not tid:
                break

            poller = accs[cursor % len(accs)]
            cursor += 1
            cl = poller['cl']

            try:
                items = self._fast_fetch_items(cl, tid, limit=6)
                if items:
                    with self.lock:
                        self.reply_targets = items

                authorized_pks = {adm_pk} | set(coadm_map.keys())

                for m_item in reversed(items):
                    mid = m_item['id']
                    sender_pk = m_item['user_id']
                    raw_text = m_item['text']

                    with self.lock:
                        if mid in self.seen_chat_msg_ids:
                            continue
                        self.seen_chat_msg_ids.add(mid)

                    if sender_pk not in bot_pks and raw_text and ar_map and not raw_text.startswith('!'):
                        low_msg = raw_text.lower()
                        for trig_k, resp_v in ar_map.items():
                            if trig_k == low_msg or re.search(rf'\b{re.escape(trig_k)}\b', low_msg):
                                self.cmd_pool.submit(self._reply_by_mode, tid, resp_v, m_item, cl)
                                break

                    if sender_pk not in authorized_pks:
                        continue

                    if react_emoji and not raw_text.lower().startswith(('!stopreact', '!sall')):
                        with self.lock:
                            already_reacted = mid in self.reacted_msg_ids
                            if not already_reacted:
                                self.reacted_msg_ids.add(mid)
                        if not already_reacted:
                            self.cmd_pool.submit(self._react_all_accounts, tid, mid, react_emoji)

                    if not raw_text.startswith('!'):
                        continue

                    sender_name = self.user_cache.get(
                        sender_pk,
                        adm_user if sender_pk == adm_pk else coadm_map.get(sender_pk, sender_pk)
                    )

                    self.cmd_pool.submit(
                        self._dispatch_userbot_command,
                        m_item, sender_pk, sender_name, cl, tid, adm_pk, adm_user, items, authorized_pks
                    )

            except STOP_EXCEPTIONS as e:
                self.add_log('ERROR', f'[WORKER #{agent_id}] Rate limited: {type(e).__name__}')
                self.stop_event.wait(timeout=2.0)
            except Exception:
                pass

            self.stop_event.wait(timeout=0.08)

    def _spawn_userbot_poll_agents(self, num_agents=10):
        step = 0.08 / max(1, num_agents)
        for idx in range(num_agents):
            t = threading.Thread(
                target=self._single_poll_agent_worker,
                args=(idx, idx * step),
                daemon=True,
            )
            t.start()

        while not self.stop_event.is_set():
            self.stop_event.wait(timeout=0.5)

        with self.lock:
            self.running = False

    def _safe_song_task(self, song_q, req_user, cl, tid, cmd_msg_obj=None):
        try:
            self._fetch_and_send_song(song_q, req_user, reply_to_msg=cmd_msg_obj)
        except Exception as e:
            with self.lock:
                self.failed_count += 1
            self.add_log('ERROR', f'[SONG] Failed "{song_q}": {e}')
            try:
                self._reply_by_mode(tid, f'❌ Song error ({song_q}): {e}', cmd_msg_obj, cl)
            except Exception:
                pass

    def _run_song_listener(self):
        cursor = 0
        while not self.stop_event.is_set():
            with self.lock:
                accs = list(self.accounts)
                tid = self.thread_id
            if not accs or not tid:
                break

            poller = accs[cursor % len(accs)]
            cursor += 1
            cl = poller['cl']

            try:
                items = self._fast_fetch_items(cl, tid, limit=8)
                for m_item in reversed(items):
                    mid = m_item['id']
                    with self.lock:
                        if mid in self.seen_chat_msg_ids:
                            continue
                        self.seen_chat_msg_ids.add(mid)

                    text = m_item['text']
                    if text.lower().startswith('!xnssong '):
                        song_query = text[9:].strip()
                        uid = m_item['user_id']
                        req_user = self.user_cache.get(uid, uid or 'member')
                        if song_query:
                            self.cmd_pool.submit(
                                self._safe_song_task,
                                song_query, req_user, cl, tid, m_item
                            )
                    elif text.lower().startswith('!xyt '):
                        yt_query = text[5:].strip()
                        uid = m_item['user_id']
                        req_user = self.user_cache.get(uid, uid or 'member')
                        if yt_query:
                            self.cmd_pool.submit(
                                self._download_and_send_xyt,
                                yt_query, req_user, m_item
                            )
            except STOP_EXCEPTIONS as e:
                self.add_log('ERROR', f'[SONG MODE] Rate limited: {type(e).__name__}')
                self.stop_event.wait(timeout=3.0)
            except Exception:
                pass

            self.stop_event.wait(timeout=0.25)

        with self.lock:
            self.running = False

    def _slide_target_harvester(self):
        cursor = 0
        while not self.stop_event.is_set():
            with self.lock:
                accs = list(self.accounts)
                tid = self.thread_id
            if not accs or not tid:
                break

            poller = accs[cursor % len(accs)]
            cursor += 1
            cl = poller['cl']
            try:
                items = self._fast_fetch_items(cl, tid, limit=15)
                if items:
                    for it in items:
                        it['username'] = self.user_cache.get(it['user_id'], it['user_id'] or 'member')
                        it['text'] = (it['text'] or '[media/msg]')[:35]
                    with self.lock:
                        self.reply_targets = items
            except Exception:
                pass

            self.stop_event.wait(timeout=0.6)

    def _run_waves(self, msg, delay_sec, active_mode, tts_audio_path, tts_dur_ms):
        with self.lock:
            workers = list(self.agent_workers)
            accounts_ref = self.accounts
            target_tid = self.thread_id

        total_w = len(workers)

        def send_one(wave_num, acc_idx, agent_num):
            if self.stop_event.is_set():
                return
            acc = accounts_ref[acc_idx]
            cl = acc['cl']
            uname = acc['username']

            try:
                if active_mode == 'tts':
                    self._send_ig_voice_mp4(cl, target_tid, tts_audio_path, tts_dur_ms)
                    with self.lock:
                        acc['sent'] += 1
                        acc['status'] = 'TTS VN'
                        self.sent_count += 1
                    self.add_log('SENT', f'[TTS EXE] Wave #{wave_num} | @{uname} (#{agent_num}) -> Voice Note Sent')

                elif active_mode == 'slide':
                    with self.lock:
                        targets_snapshot = list(self.reply_targets)

                    if targets_snapshot:
                        chosen = targets_snapshot[(wave_num + agent_num + random.randint(0, len(targets_snapshot) - 1)) % len(targets_snapshot)]
                        self._send_slide_reply(cl, target_tid, msg, chosen)
                        target_label = f'@{chosen.get("username", "member")} ("{chosen.get("text", "")}")'
                    else:
                        self._send_direct_raw(cl, target_tid, msg)
                        target_label = 'thread (waiting for msgs)'

                    with self.lock:
                        acc['sent'] += 1
                        acc['status'] = 'SLIDING'
                        self.sent_count += 1
                    self.add_log('SENT', f'[SLIDE] Wave #{wave_num} | @{uname} (#{agent_num}) -> Swiped {target_label}')

                else:
                    self._send_direct_raw(cl, target_tid, msg)
                    with self.lock:
                        acc['sent'] += 1
                        acc['status'] = 'ACTIVE'
                        self.sent_count += 1
                    self.add_log('SENT', f'[NORMAL] Wave #{wave_num} | @{uname} (#{agent_num}) -> Sent')

            except STOP_EXCEPTIONS as e:
                with self.lock:
                    acc['failed'] += 1
                    acc['status'] = f'STOPPED ({type(e).__name__})'
                    self.failed_count += 1
                    self.running = False
                self.stop_event.set()
                self.add_log('ERROR', f'STOPPED @{uname} #{agent_num}: {type(e).__name__}')
            except Exception as e:
                with self.lock:
                    acc['failed'] += 1
                    acc['status'] = f'ERROR ({type(e).__name__})'
                    self.failed_count += 1
                self.add_log('ERROR', f'FAIL @{uname} #{agent_num}: {type(e).__name__} - {e}')

        with ThreadPoolExecutor(max_workers=min(max(total_w * 2, 4), 120)) as executor:
            while not self.stop_event.is_set():
                with self.lock:
                    self.wave_count += 1
                    w_num = self.wave_count
                for acc_idx, agent_num in workers:
                    if self.stop_event.is_set():
                        break
                    executor.submit(send_one, w_num, acc_idx, agent_num)
                self.stop_event.wait(timeout=delay_sec)

        with self.lock:
            self.running = False

    def snapshot(self):
        with self.lock:
            return {
                'running': self.running,
                'mode': self.mode,
                'bot_mode': self.bot_mode,
                'rotate_mode': self.rotate_mode,
                'admin_username': self.admin_username,
                'coadmins': list(self.coadmins.values()),
                'auto_react_emoji': self.auto_react_emoji,
                'slide_targets_count': len(self.reply_targets),
                'songs_served': self.songs_served,
                'total_agents': len(self.agent_workers),
                'verified_ids': len(self.accounts),
                'thread_title': self.thread_title,
                'thread_id': self.thread_id,
                'locked_name': self.locked_name,
                'name_lock_active': self.name_lock_active,
                'nc_reverts': self.nc_reverts,
                'sent_count': self.sent_count,
                'failed_count': self.failed_count,
                'wave_count': self.wave_count,
                'accounts': [
                    {
                        'username': a['username'],
                        'mask': a['mask'],
                        'agents': a['agents'],
                        'sent': a['sent'],
                        'failed': a['failed'],
                        'status': a['status'],
                    }
                    for a in self.accounts
                ],
                'logs': list(self.logs),
            }


ENGINE = Engine()

HTML_PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>XNS V2 IG // Command Panel</title>
<style>
  :root {
    --bg-base: #070a0f;
    --bg-card: rgba(15, 21, 32, 0.78);
    --bg-sub: rgba(10, 14, 22, 0.85);
    --border: rgba(56, 189, 248, 0.18);
    --text-main: #f1f5f9;
    --text-muted: #94a3b8;
    --neon-green: #10b981;
    --neon-green-glow: rgba(16, 185, 129, 0.35);
    --neon-cyan: #38bdf8;
    --neon-purple: #a855f7;
    --neon-pink: #ec4899;
    --neon-red: #f43f5e;
    --neon-amber: #f59e0b;
  }

  * {
    box-sizing: border-box;
    font-family: 'JetBrains Mono', 'Fira Code', 'Consolas', monospace;
  }

  body {
    margin: 0;
    min-height: 100vh;
    background-color: var(--bg-base);
    background-image:
      radial-gradient(circle at 15% 15%, rgba(16, 185, 129, 0.12), transparent 35%),
      radial-gradient(circle at 85% 20%, rgba(56, 189, 248, 0.12), transparent 38%),
      radial-gradient(circle at 50% 90%, rgba(168, 85, 247, 0.10), transparent 45%);
    color: var(--text-main);
    padding: 24px 16px;
    display: flex;
    justify-content: center;
  }

  /* PASSWORD GATE OVERLAY */
  .auth-overlay {
    position: fixed;
    inset: 0;
    z-index: 9999;
    background: rgba(4, 7, 13, 0.96);
    backdrop-filter: blur(22px);
    -webkit-backdrop-filter: blur(22px);
    display: flex;
    align-items: center;
    justify-content: center;
    padding: 20px;
    transition: opacity 0.55s ease, visibility 0.55s ease;
  }

  .auth-overlay.hidden {
    opacity: 0;
    visibility: hidden;
    pointer-events: none;
  }

  .auth-box {
    width: 100%;
    max-width: 440px;
    background: rgba(13, 19, 30, 0.9);
    border: 1px solid rgba(56, 189, 248, 0.35);
    border-radius: 24px;
    padding: 32px 26px;
    text-align: center;
    box-shadow: 0 25px 60px rgba(0, 0, 0, 0.8), 0 0 35px rgba(56, 189, 248, 0.15);
    animation: fadeIn 0.4s ease-out;
  }

  .auth-badge {
    display: inline-block;
    padding: 5px 12px;
    border-radius: 999px;
    font-size: 10.5px;
    font-weight: 800;
    letter-spacing: 1.4px;
    background: rgba(168, 85, 247, 0.16);
    border: 1px solid rgba(168, 85, 247, 0.45);
    color: #d8b4fe;
    margin-bottom: 14px;
  }

  .auth-title {
    font-size: 21px;
    font-weight: 800;
    margin: 0 0 8px 0;
    background: linear-gradient(90deg, #34d399, #38bdf8, #c084fc);
    -webkit-background-clip: text;
    -webkit-text-fill-color: transparent;
  }

  .auth-sub {
    font-size: 11.5px;
    color: var(--text-muted);
    margin-bottom: 22px;
  }

  .auth-input-wrap {
    display: flex;
    gap: 8px;
    margin-bottom: 14px;
  }

  .auth-input-wrap input {
    text-align: center;
    letter-spacing: 2.5px;
    font-weight: 800;
    font-size: 14px;
    border-color: rgba(56, 189, 248, 0.35);
  }

  .auth-btn {
    width: 100%;
    padding: 13px;
    border-radius: 13px;
    border: none;
    font-size: 12.5px;
    font-weight: 800;
    letter-spacing: 1px;
    text-transform: uppercase;
    cursor: pointer;
    background: linear-gradient(135deg, #10b981, #0ea5e9);
    color: #03150e;
    box-shadow: 0 8px 24px rgba(16, 185, 129, 0.35);
    transition: transform 0.2s ease, box-shadow 0.2s ease;
  }

  .auth-btn:hover {
    transform: translateY(-2px);
    box-shadow: 0 10px 30px rgba(16, 185, 129, 0.5);
  }

  .auth-err {
    margin-top: 12px;
    font-size: 11.5px;
    font-weight: 700;
    color: #fb7185;
    min-height: 18px;
  }

  @keyframes shakeBox {
    0%, 100% { transform: translateX(0); }
    20%, 60% { transform: translateX(-9px); }
    40%, 80% { transform: translateX(9px); }
  }

  .shake {
    animation: shakeBox 0.38s ease;
    border-color: #f43f5e !important;
    box-shadow: 0 0 28px rgba(244, 63, 94, 0.45) !important;
  }

  /* WELCOME ANIMATION SCREEN */
  .welcome-screen {
    display: none;
    text-align: center;
    padding: 28px 18px;
  }

  .welcome-glow {
    font-size: 24px;
    font-weight: 900;
    letter-spacing: 1.8px;
    background: linear-gradient(90deg, #34d399, #38bdf8, #c084fc, #34d399);
    background-size: 250% auto;
    -webkit-background-clip: text;
    -webkit-text-fill-color: transparent;
    animation: shineGrad 1.6s linear infinite, popScale 0.55s cubic-bezier(0.16, 1, 0.3, 1);
    text-shadow: 0 0 28px rgba(56, 189, 248, 0.35);
    margin-bottom: 14px;
  }

  @keyframes shineGrad {
    to { background-position: 250% center; }
  }

  @keyframes popScale {
    0% { opacity: 0; transform: scale(0.78); }
    100% { opacity: 1; transform: scale(1); }
  }

  .welcome-bar-track {
    width: 100%;
    height: 6px;
    border-radius: 999px;
    background: rgba(255, 255, 255, 0.08);
    overflow: hidden;
    margin: 16px 0 10px 0;
  }

  .welcome-bar-fill {
    width: 0%;
    height: 100%;
    border-radius: 999px;
    background: linear-gradient(90deg, #10b981, #38bdf8, #a855f7);
    box-shadow: 0 0 14px #38bdf8;
    animation: fillProgress 1.6s ease-out forwards;
  }

  @keyframes fillProgress {
    0% { width: 0%; }
    100% { width: 100%; }
  }

  .welcome-sub {
    font-size: 11px;
    letter-spacing: 1.2px;
    color: #34d399;
    font-weight: 700;
  }

  .shell {
    width: 100%;
    max-width: 820px;
    display: none;
    animation: fadeIn 0.45s ease-out;
  }

  @keyframes fadeIn {
    from { opacity: 0; transform: translateY(10px); }
    to { opacity: 1; transform: translateY(0); }
  }

  .top-pills {
    display: flex;
    flex-wrap: wrap;
    gap: 10px;
    margin-bottom: 16px;
  }

  .pill {
    display: inline-flex;
    align-items: center;
    gap: 7px;
    padding: 7px 14px;
    border-radius: 999px;
    font-size: 11.5px;
    font-weight: 700;
    letter-spacing: 0.6px;
    background: rgba(15, 23, 42, 0.85);
    border: 1px solid var(--border);
    color: var(--text-main);
    box-shadow: 0 4px 15px rgba(0, 0, 0, 0.35);
    transition: all 0.25s ease;
  }

  .pill.status-idle {
    border-color: rgba(148, 163, 184, 0.3);
    color: #cbd5e1;
  }

  .pill.status-run {
    border-color: var(--neon-green);
    background: rgba(16, 185, 129, 0.14);
    color: #34d399;
    box-shadow: 0 0 18px var(--neon-green-glow);
  }

  .dot {
    width: 8px;
    height: 8px;
    border-radius: 50%;
    background: #64748b;
  }

  .status-run .dot {
    background: #10b981;
    box-shadow: 0 0 8px #10b981;
    animation: pulse 1.2s infinite;
  }

  @keyframes pulse {
    0%, 100% { transform: scale(1); opacity: 1; }
    50% { transform: scale(1.4); opacity: 0.5; }
  }

  .pill.cyan { border-color: rgba(56, 189, 248, 0.35); color: #7dd3fc; }
  .pill.green { border-color: rgba(16, 185, 129, 0.4); color: #34d399; }
  .pill.red { border-color: rgba(244, 63, 94, 0.4); color: #fda4af; }
  .pill.purple { border-color: rgba(168, 85, 247, 0.45); color: #d8b4fe; }
  .pill.amber { border-color: rgba(245, 158, 11, 0.45); color: #fcd34d; }

  .card {
    background: var(--bg-card);
    backdrop-filter: blur(18px);
    -webkit-backdrop-filter: blur(18px);
    border: 1px solid var(--border);
    border-radius: 24px;
    padding: 26px 24px;
    box-shadow: 0 20px 50px rgba(0, 0, 0, 0.55), inset 0 1px 0 rgba(255, 255, 255, 0.06);
  }

  .header-row {
    display: flex;
    justify-content: space-between;
    align-items: center;
    margin-bottom: 18px;
    padding-bottom: 14px;
    border-bottom: 1px solid rgba(255, 255, 255, 0.07);
  }

  h1 {
    margin: 0;
    font-size: 20px;
    font-weight: 800;
    letter-spacing: 0.4px;
    background: linear-gradient(90deg, #34d399, #38bdf8, #c084fc);
    -webkit-background-clip: text;
    -webkit-text-fill-color: transparent;
  }

  .tag-xns {
    font-size: 11px;
    padding: 4px 10px;
    border-radius: 8px;
    background: rgba(168, 85, 247, 0.15);
    border: 1px solid rgba(168, 85, 247, 0.35);
    color: #d8b4fe;
    font-weight: 700;
  }

  .sub-box {
    background: var(--bg-sub);
    border: 1px solid rgba(255, 255, 255, 0.07);
    border-radius: 18px;
    padding: 16px;
    margin-top: 16px;
    transition: border-color 0.25s ease;
  }

  .sub-box:hover {
    border-color: rgba(56, 189, 248, 0.25);
  }

  .sub-head {
    display: flex;
    justify-content: space-between;
    align-items: center;
    margin-bottom: 12px;
    font-size: 12px;
    font-weight: 700;
    letter-spacing: 0.7px;
    color: var(--neon-cyan);
  }

  .label {
    display: block;
    font-size: 11px;
    font-weight: 700;
    text-transform: uppercase;
    letter-spacing: 0.8px;
    color: var(--text-muted);
    margin: 14px 0 6px 2px;
  }

  input, textarea {
    width: 100%;
    padding: 11px 14px;
    border: 1px solid rgba(148, 163, 184, 0.22);
    border-radius: 12px;
    font-size: 12.5px;
    background: rgba(6, 9, 15, 0.85);
    color: #f8fafc;
    outline: none;
    transition: all 0.2s ease;
  }

  input::placeholder, textarea::placeholder {
    color: #475569;
  }

  input:focus, textarea:focus {
    border-color: var(--neon-green);
    box-shadow: 0 0 0 3px rgba(16, 185, 129, 0.18);
  }

  textarea {
    min-height: 82px;
    resize: vertical;
    line-height: 1.45;
  }

  .mode-grid {
    display: grid;
    grid-template-columns: repeat(5, 1fr);
    gap: 8px;
    margin-top: 6px;
  }

  @media (max-width: 720px) {
    .mode-grid { grid-template-columns: 1fr 1fr; }
  }

  .mode-card {
    padding: 10px 10px;
    border-radius: 13px;
    border: 1px solid rgba(148, 163, 184, 0.22);
    background: rgba(6, 9, 15, 0.75);
    cursor: pointer;
    transition: all 0.2s ease;
    text-align: left;
  }

  .mode-card:hover {
    border-color: rgba(56, 189, 248, 0.45);
  }

  .mode-card.active-normal {
    border-color: var(--neon-cyan);
    background: rgba(56, 189, 248, 0.12);
    box-shadow: 0 0 16px rgba(56, 189, 248, 0.22);
  }

  .mode-card.active-slide {
    border-color: var(--neon-amber);
    background: rgba(245, 158, 11, 0.12);
    box-shadow: 0 0 16px rgba(245, 158, 11, 0.22);
  }

  .mode-card.active-tts {
    border-color: var(--neon-pink);
    background: rgba(236, 72, 153, 0.13);
    box-shadow: 0 0 16px rgba(236, 72, 153, 0.25);
  }

  .mode-card.active-song {
    border-color: var(--neon-purple);
    background: rgba(168, 85, 247, 0.15);
    box-shadow: 0 0 16px rgba(168, 85, 247, 0.28);
  }

  .mode-card.active-userbot {
    border-color: var(--neon-green);
    background: rgba(16, 185, 129, 0.15);
    box-shadow: 0 0 16px rgba(16, 185, 129, 0.30);
  }

  .mode-title {
    font-size: 11px;
    font-weight: 800;
    color: #f8fafc;
    display: block;
    margin-bottom: 4px;
  }

  .mode-desc {
    font-size: 9.8px;
    color: #94a3b8;
    line-height: 1.32;
  }

  .info-hint {
    margin-top: 12px;
    padding: 11px 14px;
    border-radius: 12px;
    background: rgba(168, 85, 247, 0.12);
    border: 1px solid rgba(168, 85, 247, 0.38);
    color: #e9d5ff;
    font-size: 11.5px;
    line-height: 1.5;
    display: none;
  }

  .info-hint.green {
    background: rgba(16, 185, 129, 0.12);
    border-color: rgba(16, 185, 129, 0.4);
    color: #a7f3d0;
  }

  .mini-btn {
    padding: 6px 11px;
    border-radius: 9px;
    border: 1px solid rgba(56, 189, 248, 0.35);
    background: rgba(56, 189, 248, 0.1);
    color: #7dd3fc;
    font-size: 11px;
    font-weight: 700;
    cursor: pointer;
    transition: all 0.2s ease;
  }

  .mini-btn:hover {
    background: rgba(56, 189, 248, 0.22);
    transform: translateY(-1px);
  }

  .mini-btn.del {
    border-color: rgba(244, 63, 94, 0.35);
    background: rgba(244, 63, 94, 0.1);
    color: #fda4af;
  }

  .mini-btn.del:hover {
    background: rgba(244, 63, 94, 0.25);
  }

  .mini-btn.lock {
    border-color: rgba(168, 85, 247, 0.45);
    background: rgba(168, 85, 247, 0.15);
    color: #d8b4fe;
    white-space: nowrap;
  }

  .mini-btn.lock:hover {
    background: rgba(168, 85, 247, 0.28);
  }

  .session-row, .inline-action-row {
    display: flex;
    gap: 8px;
    margin-bottom: 9px;
    animation: fadeIn 0.25s ease;
  }

  .session-row input, .inline-action-row input { flex: 1; }

  .row-2 {
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 12px;
  }

  .actions {
    display: grid;
    grid-template-columns: 1fr 1fr 0.8fr;
    gap: 11px;
    margin-top: 18px;
  }

  .btn {
    padding: 13px 12px;
    border-radius: 13px;
    border: 1px solid transparent;
    font-size: 12px;
    font-weight: 800;
    letter-spacing: 0.7px;
    cursor: pointer;
    text-transform: uppercase;
    transition: all 0.22s ease;
  }

  .btn:hover:not(:disabled) {
    transform: translateY(-2px);
  }

  .btn:active:not(:disabled) {
    transform: translateY(0);
  }

  .btn:disabled {
    opacity: 0.45;
    cursor: not-allowed;
  }

  .btn-verify {
    background: rgba(56, 189, 248, 0.14);
    border-color: rgba(56, 189, 248, 0.5);
    color: #7dd3fc;
  }
  .btn-verify:hover:not(:disabled) {
    background: rgba(56, 189, 248, 0.25);
    box-shadow: 0 6px 20px rgba(56, 189, 248, 0.25);
  }

  .btn-start {
    background: linear-gradient(135deg, #10b981, #059669);
    color: #03150e;
    box-shadow: 0 6px 20px rgba(16, 185, 129, 0.3);
  }
  .btn-start:hover:not(:disabled) {
    box-shadow: 0 8px 26px rgba(16, 185, 129, 0.5);
  }

  .btn-stop {
    background: rgba(244, 63, 94, 0.16);
    border-color: rgba(244, 63, 94, 0.55);
    color: #fda4af;
  }
  .btn-stop:hover:not(:disabled) {
    background: rgba(244, 63, 94, 0.3);
    box-shadow: 0 6px 20px rgba(244, 63, 94, 0.28);
  }

  .banner {
    margin-top: 14px;
    padding: 11px 14px;
    border-radius: 12px;
    font-size: 12px;
    font-weight: 700;
    display: none;
    animation: fadeIn 0.25s ease;
  }
  .banner.err {
    display: block;
    background: rgba(244, 63, 94, 0.14);
    color: #fda4af;
    border: 1px solid rgba(244, 63, 94, 0.45);
  }
  .banner.ok {
    display: block;
    background: rgba(16, 185, 129, 0.14);
    color: #6ee7b7;
    border: 1px solid rgba(16, 185, 129, 0.45);
  }

  table {
    width: 100%;
    border-collapse: collapse;
    font-size: 12px;
  }
  th, td {
    text-align: left;
    padding: 9px 8px;
    border-bottom: 1px solid rgba(255, 255, 255, 0.06);
  }
  th {
    font-size: 10.5px;
    color: var(--text-muted);
    text-transform: uppercase;
    letter-spacing: 0.6px;
  }
  tr:hover td {
    background: rgba(255, 255, 255, 0.02);
  }

  .badge {
    padding: 3px 8px;
    border-radius: 7px;
    font-size: 10.5px;
    font-weight: 700;
    background: rgba(56, 189, 248, 0.14);
    border: 1px solid rgba(56, 189, 248, 0.35);
    color: #7dd3fc;
  }

  .badge.ok {
    background: rgba(16, 185, 129, 0.15);
    border-color: rgba(16, 185, 129, 0.4);
    color: #34d399;
  }

  .badge.bad {
    background: rgba(244, 63, 94, 0.15);
    border-color: rgba(244, 63, 94, 0.4);
    color: #fda4af;
  }

  .log-box {
    background: #04060a;
    border: 1px solid rgba(16, 185, 129, 0.2);
    border-radius: 13px;
    padding: 12px 14px;
    height: 210px;
    overflow-y: auto;
    font-size: 11.5px;
    line-height: 1.6;
  }

  .log-box::-webkit-scrollbar { width: 6px; }
  .log-box::-webkit-scrollbar-track { background: #04060a; }
  .log-box::-webkit-scrollbar-thumb { background: #1e293b; border-radius: 4px; }

  .log-SENT { color: #34d399; }
  .log-SUCCESS { color: #38bdf8; }
  .log-WARN { color: #fbbf24; }
  .log-ERROR { color: #fb7185; }
  .log-INFO { color: #94a3b8; }
</style>
</head>
<body>

<!-- PASSWORD LOCK & WELCOME ANIMATION OVERLAY -->
<div id="authOverlay" class="auth-overlay">
  <div id="authBox" class="auth-box">
    <div id="loginFormWrap">
      <span class="auth-badge">XNS SECURITY GATE</span>
      <h2 class="auth-title">AUTHENTICATION REQUIRED</h2>
      <p class="auth-sub">Enter access password to unlock XNS IG Panel</p>
      <div class="auth-input-wrap">
        <input id="panelPassInput" type="password" placeholder="ENTER PASSWORD" autocomplete="off" onkeydown="if(event.key==='Enter') verifyPanelPass()">
        <button type="button" class="mini-btn" onclick="togglePassMask(this)">SHOW</button>
      </div>
      <button type="button" id="btnUnlock" class="auth-btn" onclick="verifyPanelPass()">UNLOCK PANEL</button>
      <div id="authErr" class="auth-err"></div>
    </div>

    <div id="welcomeScreen" class="welcome-screen">
      <div class="welcome-glow">WELCOME TO XNS IG PANEL</div>
      <div class="welcome-bar-track">
        <div class="welcome-bar-fill"></div>
      </div>
      <div class="welcome-sub">ACCESS GRANTED // INITIALIZING ENGINE...</div>
    </div>
  </div>
</div>

<!-- MAIN PANEL UI (HIDDEN UNTIL PASSWORD VERIFIED) -->
<div id="mainShell" class="shell">
  <div class="top-pills">
    <div class="pill status-idle" id="pillStatus"><span class="dot"></span><span id="statusText">IDLE</span></div>
    <div class="pill amber" id="pillMode">MODE: NORMAL</div>
    <div class="pill cyan" id="pillIds">VERIFIED IDs: 0</div>
    <div class="pill cyan" id="pillAgents">WORKERS: 0</div>
    <div class="pill green" id="pillSent">SENT: 0</div>
    <div class="pill red" id="pillFailed">FAILED: 0</div>
    <div class="pill purple" id="pillNc">NC GUARD: OFF</div>
  </div>

  <div class="card">
    <div class="header-row">
      <h1>XNS V2 IG // COMMAND PANEL</h1>
      <span class="tag-xns">XNS V2 IG</span>
    </div>

    <div class="sub-box">
      <div class="sub-head">
        <span>01. INSTAGRAM SESSION IDs (<span id="idCounter">1</span>/20)</span>
        <button type="button" class="mini-btn" onclick="addSessionRow()">+ ADD ID</button>
      </div>
      <div id="sessionList"></div>
    </div>

    <div class="sub-box">
      <div class="sub-head">
        <span>02. EXECUTION MODE, GROUP &amp; SETTINGS</span>
        <span id="groupBadge" class="badge">NOT VERIFIED</span>
      </div>

      <label class="label">Select Mode</label>
      <div class="mode-grid">
        <div id="cardNormal" class="mode-card active-normal" onclick="selectMode('normal')">
          <span class="mode-title">NORMAL MODE</span>
          <span class="mode-desc">Simultaneous text broadcast loop.</span>
        </div>
        <div id="cardSlide" class="mode-card" onclick="selectMode('slide')">
          <span class="mode-title">SLIDE MODE</span>
          <span class="mode-desc">Swipe-quotes chat messages loop.</span>
        </div>
        <div id="cardTts" class="mode-card" onclick="selectMode('tts')">
          <span class="mode-title">TTS EXE MODE</span>
          <span class="mode-desc">Hindi TTS Voice Note wave loop.</span>
        </div>
        <div id="cardSong" class="mode-card" onclick="selectMode('song')">
          <span class="mode-title">SONG MODE</span>
          <span class="mode-desc">Public !xnssong / !xyt listener.</span>
        </div>
        <div id="cardUserbot" class="mode-card" onclick="selectMode('userbot')">
          <span class="mode-title">XNS V2 IG BOT</span>
          <span class="mode-desc">ECO/RAGE Multi-GC Userbot.</span>
        </div>
      </div>

      <label class="label">Instagram Group Link (Direct Thread URL)</label>
      <input id="groupUrl" type="text" placeholder="https://www.instagram.com/direct/t/THREAD_ID/">

      <div id="userbotAdminWrap" style="display:none;">
        <label class="label">Main Bot Admin @Username (Required for XNS V2 IG)</label>
        <input id="adminUsername" type="text" placeholder="Enter Main Admin @username">
      </div>

      <label class="label">Please Enter Group New Name (Auto-Revert Lock)</label>
      <div class="inline-action-row">
        <input id="groupNewName" type="text" placeholder="Enter group new name (bot will auto-revert if anyone changes it)">
        <button type="button" class="mini-btn lock" onclick="lockGroupName(true)">LOCK NAME</button>
        <button type="button" class="mini-btn del" onclick="lockGroupName(false)">UNLOCK</button>
      </div>

      <div id="waveConfigWrap">
        <div class="row-2">
          <div>
            <label class="label">Concurrency Workers (1 - 100)</label>
            <input id="totalAgents" type="number" min="1" max="100" value="10">
          </div>
          <div>
            <label class="label">Wave Delay (100 - 5000 ms)</label>
            <input id="delayMs" type="number" min="100" max="5000" value="500">
          </div>
        </div>

        <label class="label">Payload Message / Hindi TTS Script (Synced with xns.txt)</label>
        <textarea id="msgText" placeholder="Enter text message (or Hindi TTS script for TTS EXE Mode)..."></textarea>
      </div>

      <div id="songHintBox" class="info-hint">
        🎵 <strong>SONG &amp; YT VIDEO MODE SELECTED:</strong> Bas <strong>1. PROBE &amp; AUTO-START SONG</strong> dabate hi bot live ho jayega. Group mein koi bhi <code>!xnssong &lt;song name&gt;</code> (audio) ya <code>!xyt &lt;song name&gt;</code> (video) likhega toh bot download karke group mein bhej dega.
      </div>

      <div id="userbotHintBox" class="info-hint green">
        ⚡ <strong>XNS V2 IG COMMANDS (!P 1 TO !P 6):</strong><br>
        <code>!help</code>, <code>!p 2..6</code>, <code>!xyt</code>, <code>!xsong</code>, <code>!clone</code>, <code>!res</code>, <code>!cloneall</code>, <code>!resall</code>, <code>!autoreply</code>, <code>!delreply</code>, <code>!listreplies</code>, <code>!showbots</code>, <code>!delbot</code>, <code>!mainbot</code>, <code>!botstat</code>, <code>!rotate</code>, <code>!say</code>, <code>!reactall</code>, <code>!sall</code>, <code>!reel</code>, <code>!pro</code>, <code>!gcs</code>, <code>!active</code>, <code>!ses</code>, <code>!eco</code>, <code>!rage</code>
      </div>
    </div>

    <div id="banner" class="banner"></div>

    <div class="actions">
      <button id="btnVerify" class="btn btn-verify" onclick="verifySetup()">1. Probe &amp; Verify</button>
      <button id="btnStart" class="btn btn-start" onclick="startLoop()">2. Start Wave Loop</button>
      <button id="btnStop" class="btn btn-stop" onclick="stopLoop()">Stop</button>
    </div>

    <div class="sub-box">
      <div class="sub-head">
        <span>03. ACTIVE IDs &amp; LIVE PER-ID TELEMETRY</span>
        <span id="waveCounter">WAVE: 0</span>
      </div>
      <table>
        <thead>
          <tr>
            <th>Account</th>
            <th>Workers</th>
            <th>Sent</th>
            <th>Fail</th>
            <th>Status</th>
          </tr>
        </thead>
        <tbody id="accTable">
          <tr><td colspan="5" style="color:#64748b;">No accounts verified yet.</td></tr>
        </tbody>
      </table>
    </div>

    <div class="sub-box">
      <div class="sub-head">
        <span>04. LIVE EXECUTION CONSOLE</span>
        <button type="button" class="mini-btn del" onclick="clearLogs()">CLEAR LOGS</button>
      </div>
      <div id="logBox" class="log-box">System ready. Add Session IDs, choose a mode, and click Probe &amp; Verify...</div>
    </div>
  </div>
</div>

<script>
let panelUnlocked = false;
let pollTimer = null;
let selectedMode = 'normal';

function togglePassMask(btn) {
  const inp = document.getElementById('panelPassInput');
  if (inp.type === 'password') { inp.type = 'text'; btn.textContent = 'HIDE'; }
  else { inp.type = 'password'; btn.textContent = 'SHOW'; }
}

async function verifyPanelPass() {
  const inp = document.getElementById('panelPassInput');
  const errEl = document.getElementById('authErr');
  const box = document.getElementById('authBox');
  const pwd = inp.value.trim();

  if (!pwd) {
    errEl.textContent = '⚠️ PLEASE ENTER PASSWORD!';
    box.classList.remove('shake');
    void box.offsetWidth;
    box.classList.add('shake');
    return;
  }

  try {
    const res = await fetch('/api/auth', {
      method: 'POST',
      headers: {'Content-Type': 'application/json'},
      body: JSON.stringify({password: pwd})
    });
    const data = await res.json();

    if (!data.ok) {
      errEl.textContent = '❌ ACCESS DENIED // WRONG PASSWORD';
      inp.value = '';
      inp.focus();
      box.classList.remove('shake');
      void box.offsetWidth;
      box.classList.add('shake');
      return;
    }

    // Correct Password -> Show WELCOME TO XNS IG PANEL Animation
    panelUnlocked = true;
    errEl.textContent = '';
    document.getElementById('loginFormWrap').style.display = 'none';
    document.getElementById('welcomeScreen').style.display = 'block';

    setTimeout(() => {
      document.getElementById('authOverlay').classList.add('hidden');
      document.getElementById('mainShell').style.display = 'block';
      initMainPanel();
    }, 1750);

  } catch (e) {
    errEl.textContent = '❌ Connection error: ' + e;
  }
}

async function initMainPanel() {
  try {
    const res = await fetch('/api/init');
    const data = await res.json();
    document.getElementById('msgText').value = data.default_msg || '';
  } catch (e) {}
  pollState();
  if (!pollTimer) {
    pollTimer = setInterval(pollState, 400);
  }
}

function selectMode(mode) {
  selectedMode = mode;
  document.getElementById('cardNormal').className = 'mode-card' + (mode === 'normal' ? ' active-normal' : '');
  document.getElementById('cardSlide').className = 'mode-card' + (mode === 'slide' ? ' active-slide' : '');
  document.getElementById('cardTts').className = 'mode-card' + (mode === 'tts' ? ' active-tts' : '');
  document.getElementById('cardSong').className = 'mode-card' + (mode === 'song' ? ' active-song' : '');
  document.getElementById('cardUserbot').className = 'mode-card' + (mode === 'userbot' ? ' active-userbot' : '');

  const isSong = (mode === 'song');
  const isUserbot = (mode === 'userbot');
  const hideWave = (isSong || isUserbot);

  document.getElementById('waveConfigWrap').style.display = hideWave ? 'none' : 'block';
  document.getElementById('songHintBox').style.display = isSong ? 'block' : 'none';
  document.getElementById('userbotHintBox').style.display = isUserbot ? 'block' : 'none';
  document.getElementById('userbotAdminWrap').style.display = isUserbot ? 'block' : 'none';

  if (isSong) document.getElementById('btnVerify').textContent = '1. Probe & Auto-Start Song';
  else if (isUserbot) document.getElementById('btnVerify').textContent = '1. Probe & Start XNS V2';
  else document.getElementById('btnVerify').textContent = '1. Probe & Verify';

  const label = mode === 'tts' ? 'TTS EXE' : (mode === 'userbot' ? 'XNS V2 IG' : mode.toUpperCase());
  document.getElementById('pillMode').textContent = 'MODE: ' + label;
}

function addSessionRow(val = '') {
  const list = document.getElementById('sessionList');
  if (list.children.length >= 20) return;
  const row = document.createElement('div');
  row.className = 'session-row';
  row.innerHTML = `
    <input type="password" class="sess-input" placeholder="Paste Instagram sessionid cookie (masked)" value="${val}">
    <button type="button" class="mini-btn" onclick="toggleMask(this)">SHOW</button>
    <button type="button" class="mini-btn del" onclick="removeRow(this)">X</button>
  `;
  list.appendChild(row);
  updateIdCounter();
}

function toggleMask(btn) {
  const inp = btn.previousElementSibling;
  if (inp.type === 'password') { inp.type = 'text'; btn.textContent = 'HIDE'; }
  else { inp.type = 'password'; btn.textContent = 'SHOW'; }
}

function removeRow(btn) {
  const list = document.getElementById('sessionList');
  if (list.children.length <= 1) {
    list.querySelector('input').value = '';
    return;
  }
  btn.parentElement.remove();
  updateIdCounter();
}

function updateIdCounter() {
  document.getElementById('idCounter').textContent = document.getElementById('sessionList').children.length;
}

function showBanner(type, msg) {
  const b = document.getElementById('banner');
  b.className = 'banner ' + type;
  b.textContent = msg;
}

async function verifySetup() {
  if (!panelUnlocked) return;
  const sessions = Array.from(document.querySelectorAll('.sess-input')).map(i => i.value.trim()).filter(Boolean);
  const groupUrl = document.getElementById('groupUrl').value.trim();
  const totalAgents = parseInt(document.getElementById('totalAgents').value || '10', 10);
  const adminUser = document.getElementById('adminUsername').value.trim();

  showBanner('ok', 'Probing Session IDs and verifying target group...');
  document.getElementById('btnVerify').disabled = true;

  try {
    const res = await fetch('/api/verify', {
      method: 'POST',
      headers: {'Content-Type': 'application/json'},
      body: JSON.stringify({
        sessions,
        group_url: groupUrl,
        total_agents: totalAgents,
        mode: selectedMode,
        admin_user: adminUser
      })
    });
    const data = await res.json();
    if (!data.ok) {
      showBanner('err', data.error);
    } else if (data.auto_started && selectedMode === 'userbot') {
      showBanner('ok', 'XNS V2 IG active! Group chat mein !help ya !xyt <song> bhejo.');
    } else if (data.auto_started && selectedMode === 'song') {
      showBanner('ok', 'SONG MODE active! Group mein "!xnssong <song>" ya "!xyt <song>" bhejo.');
    } else {
      showBanner('ok', 'Verified! Ab "2. START WAVE LOOP" dabao.');
    }
  } catch (e) {
    showBanner('err', 'Request error: ' + e);
  } finally {
    document.getElementById('btnVerify').disabled = false;
    pollState();
  }
}

async function lockGroupName(enable) {
  if (!panelUnlocked) return;
  const newName = document.getElementById('groupNewName').value.trim();
  const res = await fetch('/api/lock_name', {
    method: 'POST',
    headers: {'Content-Type': 'application/json'},
    body: JSON.stringify({new_name: newName, enable})
  });
  const data = await res.json();
  if (!data.ok) {
    showBanner('err', data.error);
  } else {
    showBanner('ok', enable ? ('Group name locked to: "' + newName + '" (Auto-revert active)') : 'Group name lock disabled.');
  }
  pollState();
}

async function startLoop() {
  if (!panelUnlocked) return;
  const msg = document.getElementById('msgText').value;
  const delayMs = parseInt(document.getElementById('delayMs').value || '500', 10);
  const newGroupName = document.getElementById('groupNewName').value.trim();
  if (selectedMode === 'tts') {
    showBanner('ok', 'Synthesizing Hindi TTS voice & encoding AAC MP4...');
  }
  const res = await fetch('/api/start', {
    method: 'POST',
    headers: {'Content-Type': 'application/json'},
    body: JSON.stringify({msg, delay_ms: delayMs, new_group_name: newGroupName, mode: selectedMode})
  });
  const data = await res.json();
  if (!data.ok) {
    showBanner('err', data.error);
  } else if (selectedMode === 'userbot') {
    showBanner('ok', 'XNS V2 IG active! Group chat mein !help ya !xyt <song> bhejo.');
  } else if (selectedMode === 'song') {
    showBanner('ok', 'SONG MODE active! Group mein "!xnssong <song>" ya "!xyt <song>" bhejo.');
  } else {
    const label = selectedMode === 'tts' ? 'TTS EXE' : selectedMode.toUpperCase();
    showBanner('ok', label + ' MODE active! Press STOP to halt.');
  }
  pollState();
}

async function stopLoop() {
  if (!panelUnlocked) return;
  await fetch('/api/stop', {method: 'POST'});
  showBanner('err', 'Execution halted.');
  pollState();
}

async function clearLogs() {
  if (!panelUnlocked) return;
  await fetch('/api/clear_logs', {method: 'POST'});
  document.getElementById('logBox').innerHTML = 'Logs cleared.';
}

async function pollState() {
  if (!panelUnlocked) return;
  try {
    const res = await fetch('/api/state');
    const s = await res.json();

    const pillStatus = document.getElementById('pillStatus');
    const statusText = document.getElementById('statusText');
    if (s.running) {
      pillStatus.className = 'pill status-run';
      statusText.textContent = 'RUNNING';
      const activeLbl = s.mode === 'tts' ? 'TTS EXE' : (s.mode === 'userbot' ? 'XNS V2 IG' : s.mode.toUpperCase());
      let extra = '';
      if (s.mode === 'slide') extra = ` (${s.slide_targets_count} targets)`;
      if (s.mode === 'song') extra = ` (${s.songs_served} media)`;
      if (s.mode === 'userbot') extra = ` [${(s.bot_mode || 'eco').toUpperCase()}]`;
      document.getElementById('pillMode').textContent = 'MODE: ' + activeLbl + extra;
    } else {
      pillStatus.className = 'pill status-idle';
      statusText.textContent = 'IDLE';
      const selLbl = selectedMode === 'tts' ? 'TTS EXE' : (selectedMode === 'userbot' ? 'XNS V2 IG' : selectedMode.toUpperCase());
      document.getElementById('pillMode').textContent = 'MODE: ' + selLbl;
    }

    document.getElementById('pillIds').textContent = 'VERIFIED IDs: ' + s.verified_ids;
    document.getElementById('pillAgents').textContent = 'WORKERS: ' + s.total_agents;
    document.getElementById('pillSent').textContent = 'SENT: ' + s.sent_count;
    document.getElementById('pillFailed').textContent = 'FAILED: ' + s.failed_count;

    if (s.mode === 'userbot' && s.admin_username) {
      const reactTag = s.auto_react_emoji ? ` | REACT:${s.auto_react_emoji}` : '';
      document.getElementById('waveCounter').textContent = `ADMIN: @${s.admin_username} | CO: ${s.coadmins.length}${reactTag}`;
    } else if (s.mode === 'song') {
      document.getElementById('waveCounter').textContent = 'MEDIA SENT: ' + s.songs_served;
    } else {
      document.getElementById('waveCounter').textContent = 'WAVE: ' + s.wave_count;
    }

    const pillNc = document.getElementById('pillNc');
    if (s.name_lock_active) {
      pillNc.textContent = 'NC GUARD: LOCKED (' + s.nc_reverts + ' reverts)';
    } else {
      pillNc.textContent = 'NC GUARD: OFF';
    }

    const gb = document.getElementById('groupBadge');
    if (s.thread_title) {
      gb.className = 'badge ok';
      gb.textContent = 'GROUP: ' + s.thread_title;
    } else {
      gb.className = 'badge';
      gb.textContent = 'NOT VERIFIED';
    }

    const tbody = document.getElementById('accTable');
    if (s.accounts.length === 0) {
      tbody.innerHTML = '<tr><td colspan="5" style="color:#64748b;">No accounts verified yet.</td></tr>';
    } else {
      tbody.innerHTML = s.accounts.map(a => {
        const badgeCls = (a.status.startsWith('STOP') || a.status.startsWith('ERR')) ? 'badge bad' : 'badge ok';
        return `
          <tr>
            <td><strong style="color:#f8fafc;">@${a.username}</strong><br><span style="color:#64748b;font-size:10.5px;">${a.mask}</span></td>
            <td style="color:#7dd3fc;font-weight:700;">${a.agents}</td>
            <td style="color:#34d399;font-weight:700;">${a.sent}</td>
            <td style="color:#fb7185;font-weight:700;">${a.failed}</td>
            <td><span class="${badgeCls}">${a.status}</span></td>
          </tr>
        `;
      }).join('');
    }

    const logBox = document.getElementById('logBox');
    if (s.logs.length > 0) {
      logBox.innerHTML = s.logs.map(l =>
        `<div class="log-${l.level}">[${l.time}] [${l.level}] ${l.text}</div>`
      ).join('');
    }
  } catch (e) {}
}

window.addEventListener('DOMContentLoaded', () => {
  addSessionRow();
  const inp = document.getElementById('panelPassInput');
  if (inp) inp.focus();
});
</script>
</body>
</html>
"""


class Handler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        return

    def _send_json(self, payload, status=200):
        body = json.dumps(payload).encode('utf-8')
        self.send_response(status)
        self.send_header('Content-Type', 'application/json; charset=utf-8')
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if self.path == '/':
            body = HTML_PAGE.encode('utf-8')
            self.send_response(200)
            self.send_header('Content-Type', 'text/html; charset=utf-8')
            self.send_header('Content-Length', str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        elif self.path == '/api/init':
            default_msg = XNS_TXT.read_text(encoding='utf-8-sig') if XNS_TXT.exists() else ''
            self._send_json({'default_msg': default_msg})
        elif self.path == '/api/state':
            self._send_json(ENGINE.snapshot())
        else:
            self.send_error(404)

    def do_POST(self):
        length = int(self.headers.get('Content-Length', 0))
        raw = self.rfile.read(length).decode('utf-8') if length else '{}'
        try:
            data = json.loads(raw)
        except json.JSONDecodeError:
            data = {}

        if self.path == '/api/auth':
            submitted = str(data.get('password', '')).strip()
            if submitted == PANEL_PASSWORD:
                self._send_json({'ok': True})
            else:
                self._send_json({'ok': False, 'error': 'Invalid password'}, status=401)
        elif self.path == '/api/verify':
            res = ENGINE.verify_setup(
                data.get('total_agents', 10),
                data.get('sessions', []),
                data.get('group_url', ''),
                data.get('mode', 'normal'),
                data.get('admin_user', ''),
            )
            self._send_json(res)
        elif self.path == '/api/lock_name':
            res = ENGINE.set_name_lock(
                data.get('new_name', ''),
                bool(data.get('enable', True)),
            )
            self._send_json(res)
        elif self.path == '/api/start':
            res = ENGINE.start_loop(
                data.get('msg', ''),
                data.get('delay_ms', 500),
                data.get('new_group_name', ''),
                data.get('mode', 'normal'),
            )
            self._send_json(res)
        elif self.path == '/api/stop':
            res = ENGINE.stop_loop()
            self._send_json(res)
        elif self.path == '/api/clear_logs':
            self._send_json(ENGINE.clear_logs())
        else:
            self.send_error(404)


def main():
    server = ThreadingHTTPServer((HOST, PORT), Handler)
    display_host = '127.0.0.1' if HOST == '0.0.0.0' else HOST
    url = f'http://{display_host}:{PORT}/'
    print(f'===== XNS V2 IG WEB DASHBOARD RUNNING AT {url} =====', flush=True)
    print('Browser window opening automatically... (Press Ctrl+C to close server)', flush=True)
    threading.Timer(0.5, lambda: webbrowser.open(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        ENGINE.stop_loop()
        server.server_close()
        print('\n[XNS V2 IG] Server closed.', flush=True)


if __name__ == '__main__':
    main()
