/*
 * See LICENSE file for copyright and license details.
 */

#include <sys/wait.h>
#include <sys/stat.h>
#include <locale.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <X11/Xatom.h>
#include <X11/keysym.h>
#include <X11/Xlib.h>
#include <X11/Xproto.h>
#include <X11/Xutil.h>
#include <X11/XKBlib.h>
#include <X11/Xft/Xft.h>

#include "arg.h"

#include <sys/types.h>
#include <dirent.h>
#include <limits.h>
 
/* XEMBED messages */
#define XEMBED_EMBEDDED_NOTIFY          0
#define XEMBED_WINDOW_ACTIVATE          1
#define XEMBED_WINDOW_DEACTIVATE        2
#define XEMBED_REQUEST_FOCUS            3
#define XEMBED_FOCUS_IN                 4
#define XEMBED_FOCUS_OUT                5
#define XEMBED_FOCUS_NEXT               6
#define XEMBED_FOCUS_PREV               7
/* 8-9 were used for XEMBED_GRAB_KEY/XEMBED_UNGRAB_KEY */
#define XEMBED_MODALITY_ON              10
#define XEMBED_MODALITY_OFF             11
#define XEMBED_REGISTER_ACCELERATOR     12
#define XEMBED_UNREGISTER_ACCELERATOR   13
#define XEMBED_ACTIVATE_ACCELERATOR     14

/* Details for  XEMBED_FOCUS_IN: */
#define XEMBED_FOCUS_CURRENT            0
#define XEMBED_FOCUS_FIRST              1
#define XEMBED_FOCUS_LAST               2

/* Macros */
#define MAX(a, b)               ((a) > (b) ? (a) : (b))
#define MIN(a, b)               ((a) < (b) ? (a) : (b))
#define LENGTH(x)               (sizeof((x)) / sizeof(*(x)))
#define CLEANMASK(mask)         (mask & ~(numlockmask | LockMask))
#define TEXTW(x)                (textnw(x, strlen(x)) + dc.font.height)

enum { ColFG, ColBG, ColLast };       /* color */
enum { WMProtocols, WMDelete, WMName, WMState, WMFullscreen,
       XEmbed, WMSelectTab, WMPID, WMLast }; /* default atoms */

typedef union {
	int i;
	const void *v;
} Arg;

typedef struct {
	unsigned int mod;
	KeySym keysym;
	void (*func)(const Arg *);
	const Arg arg;
} Key;

typedef struct {
	int x, y, w, h;
	int dw, dh;
	XftColor norm[ColLast];
	XftColor sel[ColLast];
	XftColor urg[ColLast];
	Drawable drawable;
	XftDraw *xftdraw;
	GC gc;
	struct {
		int ascent;
		int descent;
		int height;
		XftFont *xfont;
	} font;
} DC; /* draw context */

typedef struct {
	char name[256];
	Window win;
	int tabx;
	int w, h;
	Bool urgent;
	Bool closed;
  pid_t pid;
  pid_t spid; /// shell pid
  pid_t cpid; /// child pid running inside shell
  char summary[4096];
  struct timespec summary_ts;
} Client;

/* function declarations */
static void adopt(Window w);
static void buttonpress(const XEvent *e);
static void cleanup(void);
static void clientmessage(const XEvent *e);
static void configurenotify(const XEvent *e);
static void configurerequest(const XEvent *e);
static void createnotify(const XEvent *e);
static void destroynotify(const XEvent *e);
static void detachtab(const Arg *arg);
static void die(const char *errstr, ...);
static void drawbar(void);
static void drawtext(const char *text, XftColor col[ColLast]);
static void *ecalloc(size_t n, size_t size);
static void *erealloc(void *o, size_t size);
static void expose(const XEvent *e);
static void focus(int c);
static void focusin(const XEvent *e);
static void focusonce(const Arg *arg);
static void focusurgent(const Arg *arg);
static void fullscreen(const Arg *arg);
static char *getatom(int a);
static int getclient(Window w);
static XftColor getcolor(const char *colstr);
static int getfirsttab(void);
static Bool gettextprop(Window w, Atom atom, char *text, unsigned int size);
static void initfont(const char *fontstr);
static Bool isprotodel(int c);
static void keypress(const XEvent *e);
static void killclient(const Arg *arg);
static void manage(Window win);
static void maprequest(const XEvent *e);
static void move(const Arg *arg);
static void movetab(const Arg *arg);
static void propertynotify(const XEvent *e);
static void resize(int c, int w, int h);
static void rotate(const Arg *arg);
static void run(void);
static char *selfpath(void);
static void sendxembed(int c, long msg, long detail, long d1, long d2);
static void setcmd(int argc, char *argv[], int);
static void setup(void);
static void spawn(const Arg *arg);
static pid_t spawnpid(const Arg *arg);
static int textnw(const char *text, unsigned int len);
static void toggle(const Arg *arg);
static void unmanage(int c);
static void unmapnotify(const XEvent *e);
static void updatenumlockmask(void);
static void updatetitle(int c, Bool redraw);
static int xerror(Display *dpy, XErrorEvent *ee);
static void xsettitle(Window w, const char *str);

static pid_t get_client_pid(Window w);
static void update_client_summary(Client* c, Bool force);
static void requestdrawbar(void);

/* variables */
static int screen;
static void (*handler[LASTEvent]) (const XEvent *) = {
	[ButtonPress] = buttonpress,
	[ClientMessage] = clientmessage,
	[ConfigureNotify] = configurenotify,
	[ConfigureRequest] = configurerequest,
	[CreateNotify] = createnotify,
	[UnmapNotify] = unmapnotify,
	[DestroyNotify] = destroynotify,
	[Expose] = expose,
	[FocusIn] = focusin,
	[KeyPress] = keypress,
	[MapRequest] = maprequest,
	[PropertyNotify] = propertynotify,
};
static int bh, obh, wx, wy, ww, wh;
static unsigned int numlockmask;
static Bool running = True, nextfocus, doinitspawn = True,
            fillagain = False, closelastclient = False,
            killclientsfirst = False;
static Display *dpy;
static DC dc;
static Atom wmatom[WMLast];
static Window root, win;
static Client **clients;
static int nclients, sel = -1, lastsel = -1;
static int (*xerrorxlib)(Display *, XErrorEvent *);
static int cmd_append_pos;
static char winid[64];
static char **cmd;
static char *wmname = "tabbed";
static const char *geometry;

/* -a: window handed over by another tabbed instance, adopted at startup. */
static Window adoptwin = None;
/* Window we just handed to another instance. Guards against re-adopting it
 * from a MapRequest that was already queued when we let go. */
static Window lastdetached = None;
/* Snapshot of argv taken before ARGBEGIN, which mutates the array in place
 * (arg.h:24,26 do argv[0]++). detachtab() rebuilds the original invocation
 * from this so the new session inherits our flags and command. */
static char **origargv;
static int origargc;

char *argv0;

static uid_t uid = 0;
static Bool update_summary = True;
static Bool in_event_loop = False;
static Bool bar_dirty = False;
static char cur_wintitle[256];

/* configuration, allows nested code to access above variables */
#include "config.h"

/* Take over a window that already exists -- handed to us by the detachtab()
 * of another tabbed instance. Must run after XSetErrorHandler() so a stale
 * window id comes back as a failed request rather than an abort.
 *
 * The checks are not paranoia: XReparentWindow/BadMatch is *not* in xerror()'s
 * ignore list, so reparenting across roots would exit(). And a dead window
 * would leave a permanent phantom tab, since every request against it fails
 * silently as BadWindow. */
void
adopt(Window w)
{
	XWindowAttributes wa;

	if (!XGetWindowAttributes(dpy, w, &wa))
		die("%s: window 0x%lx does not exist\n", argv0, w);
	if (wa.root != root)
		die("%s: window 0x%lx is on another screen\n", argv0, w);

	manage(w);
}

void
buttonpress(const XEvent *e)
{
	const XButtonPressedEvent *ev = &e->xbutton;
	int i, fc;
	Arg arg;

	if (ev->y < 0 || ev->y > bh)
		return;

	if (((fc = getfirsttab()) > 0 && ev->x < TEXTW(before)) || ev->x < 0)
		return;

	for (i = fc; i < nclients; i++) {
		if (clients[i]->tabx > ev->x) {
			switch (ev->button) {
			case Button1:
				focus(i);
				break;
			case Button2:
				focus(i);
				killclient(NULL);
				break;
			case Button4: /* FALLTHROUGH */
			case Button5:
				arg.i = ev->button == Button4 ? -1 : 1;
				rotate(&arg);
				break;
			}
			break;
		}
	}
}

void
cleanup(void)
{
	int i;

	for (i = nclients - 1; i >= 0; i--) {
		focus(i);
		killclient(NULL);
		XReparentWindow(dpy, clients[i]->win, root, 0, 0);
		unmanage(i);
	}
	free(clients);
	clients = NULL;

	if (dc.xftdraw) {
		XftDrawDestroy(dc.xftdraw);
		dc.xftdraw = NULL;
	}
	XFreePixmap(dpy, dc.drawable);
	XFreeGC(dpy, dc.gc);
	XDestroyWindow(dpy, win);
	XSync(dpy, False);
	free(cmd);
}

void
clientmessage(const XEvent *e)
{
	const XClientMessageEvent *ev = &e->xclient;

	if (ev->message_type == wmatom[WMProtocols] &&
	    ev->data.l[0] == wmatom[WMDelete]) {
		if (nclients > 1 && killclientsfirst) {
			killclient(0);
			return;
		}
		running = False;
	}
}

void
configurenotify(const XEvent *e)
{
	const XConfigureEvent *ev = &e->xconfigure;
	XEvent next;
	int nw = ev->width, nh = ev->height;

	if (ev->window != win)
		return;

	/* Coalesce queued ConfigureNotify events during interactive resize. */
	while (XCheckTypedWindowEvent(dpy, win, ConfigureNotify, &next)) {
		nw = next.xconfigure.width;
		nh = next.xconfigure.height;
	}

	if (nw != ww || nh != wh) {
		ww = nw;
		wh = nh;

		if (!obh && (wh <= bh)) {
			obh = bh;
			bh = 0;
		} else if (!bh && (wh > obh)) {
			bh = obh;
			obh = 0;
		}

		/* Only allocate bar-height pixmap (ww x bh), not full window height. */
		if (ww > 0 && bh > 0 && (ww != dc.dw || bh != dc.dh)) {
			XFreePixmap(dpy, dc.drawable);
			dc.drawable = XCreatePixmap(dpy, root, ww, bh,
			              DefaultDepth(dpy, screen));
			dc.dw = ww;
			dc.dh = bh;
			if (dc.xftdraw)
				XftDrawChange(dc.xftdraw, dc.drawable);
		}

		if (sel > -1)
			resize(sel, ww, wh - bh);
		requestdrawbar();
	}
}

void
configurerequest(const XEvent *e)
{
	const XConfigureRequestEvent *ev = &e->xconfigurerequest;
	XWindowChanges wc;
	int c;

	if ((c = getclient(ev->window)) > -1) {
		wc.x = 0;
		wc.y = bh;
		wc.width = ww;
		wc.height = wh - bh;
		wc.border_width = 0;
		wc.sibling = ev->above;
		wc.stack_mode = ev->detail;
		XConfigureWindow(dpy, clients[c]->win, ev->value_mask, &wc);
	}
}

void
createnotify(const XEvent *e)
{
	const XCreateWindowEvent *ev = &e->xcreatewindow;

	if (ev->window != win && getclient(ev->window) < 0)
		manage(ev->window);
}

void
destroynotify(const XEvent *e)
{
	const XDestroyWindowEvent *ev = &e->xdestroywindow;
	int c;

	if ((c = getclient(ev->window)) > -1)
		unmanage(c);
}

/* Hand the selected tab to a brand new tabbed instance, without restarting
 * the program inside it. Nothing here may fail once the X surgery starts, so
 * all allocation and path resolution happens up front. */
void
detachtab(const Arg *arg)
{
	Window w;
	int i;
	char wid[32], *self, **nargv;
	Arg a;

	/* Popping out the only tab just trades one window for another, and with
	 * -c (closelastclient) it would tear down this whole session. */
	if (sel < 0 || nclients <= 1)
		return;

	/* --- everything that can fail, before we touch X --- */
	self = selfpath();
	/* A bare name is left to execvp's PATH search; a path we can check. */
	if (strchr(self, '/') && access(self, X_OK) != 0) {
		fprintf(stderr, "%s: cannot re-exec %s\n", argv0, self);
		return;
	}

	w = clients[sel]->win;
	snprintf(wid, sizeof wid, "0x%lx", w);

	/* new argv: <self> -a <wid> <our own original args...> */
	nargv = ecalloc(origargc + 3, sizeof *nargv);
	nargv[0] = self;
	nargv[1] = "-a";
	nargv[2] = wid;
	for (i = 1; i < origargc; i++)
		nargv[i + 2] = origargv[i];

	/* --- point of no return --- */

	/* Drop the tab first. win carries SubstructureNotifyMask, so the
	 * XUnmapWindow below delivers an UnmapNotify that would otherwise
	 * unmanage() this client a second time; after this, getclient(w) is -1
	 * and that event is a no-op. */
	unmanage(sel);
	lastdetached = w;

	/* Release our passive grabs (this only touches grabs made by us, never
	 * the embedded app's). Skipping this makes the new instance's XGrabKey
	 * fail BadAccess -- which xerror() swallows, leaving a window with
	 * silently dead keybindings. */
	XUngrabKey(dpy, AnyKey, AnyModifier, w);
	XSelectInput(dpy, w, NoEventMask);

	/* Unmap *before* reparenting: XReparentWindow re-maps a window that was
	 * mapped, and that automatic map on root is subject to the window
	 * manager's redirect, which would make the WM adopt the terminal as a
	 * normal top-level and fight the new tabbed for it. */
	XUnmapWindow(dpy, w);
	XReparentWindow(dpy, w, root, 0, 0);
	XSync(dpy, False); /* server has processed the ungrab before we fork */

	a.v = nargv;
	if (spawnpid(&a) < 0) {
		/* Could not fork: take the tab back rather than orphan it. */
		fprintf(stderr, "%s: fork failed, reattaching 0x%lx\n", argv0, w);
		lastdetached = None;
		manage(w);
	} else {
		/* If the new instance dies during its own setup the window is
		 * left unmapped on root; this id is the only way back to it
		 * (xdotool windowmap <id>). */
		fprintf(stderr, "%s: detached 0x%lx\n", argv0, w);
	}
	free(nargv); /* the child got its own copy at fork() */
}

void
die(const char *errstr, ...)
{
	va_list ap;

	va_start(ap, errstr);
	vfprintf(stderr, errstr, ap);
	va_end(ap);
	exit(EXIT_FAILURE);
}

void
requestdrawbar(void)
{
	if (in_event_loop)
		bar_dirty = True;
	else
		drawbar();
}

void
drawbar(void)
{
	XftColor *col;
	int c, cc, fc, width;
	char *name = NULL;
	const char *label;

	bar_dirty = False;

	/* Nothing valid to draw into; skip to avoid BadDrawable on X_CopyArea. */
	if (ww <= 0 || bh <= 0)
		return;

	if (nclients == 0) {
		dc.x = 0;
		dc.w = ww;
		XFetchName(dpy, win, &name);
		drawtext(name ? name : "", dc.norm);
		if (name)
			XFree(name);
		XCopyArea(dpy, dc.drawable, win, dc.gc, 0, 0, ww, bh, 0, 0);
		XFlush(dpy);

		return;
	}

	width = ww;
	cc = ww / tabwidth;
	if (nclients > cc)
		cc = (ww - TEXTW(before) - TEXTW(after)) / tabwidth;

	if ((fc = getfirsttab()) + cc < nclients) {
		dc.w = TEXTW(after);
		dc.x = width - dc.w;
		drawtext(after, dc.sel);
		width -= dc.w;
	}
	dc.x = 0;

	if (fc > 0) {
		dc.w = TEXTW(before);
		drawtext(before, dc.sel);
		dc.x += dc.w;
		width -= dc.w;
	}

	cc = MIN(cc, nclients);
	for (c = fc; c < fc + cc; c++) {
		dc.w = width / cc;
		if (c == sel) {
			col = dc.sel;
			dc.w += width % cc;
		} else {
			col = clients[c]->urgent ? dc.urg : dc.norm;
		}
		update_client_summary(clients[c], False);
		label = clients[c]->summary[0] ? clients[c]->summary : clients[c]->name;
		drawtext(label, col);
		dc.x += dc.w;
		clients[c]->tabx = dc.x;
	}
	XCopyArea(dpy, dc.drawable, win, dc.gc, 0, 0, ww, bh, 0, 0);
	XFlush(dpy);
}

void
drawtext(const char *text, XftColor col[ColLast])
{
	int i, j, x, y, h, len, olen, maxw;
	char buf[256];
	XRectangle r = { dc.x, dc.y, dc.w, dc.h };

	XSetForeground(dpy, dc.gc, col[ColBG].pixel);
	XFillRectangles(dpy, dc.drawable, dc.gc, &r, 1);
	if (!text || !*text)
		return;

	olen = strlen(text);
	h = dc.font.ascent + dc.font.descent;
	y = dc.y + (dc.h / 2) - (h / 2) + dc.font.ascent;
	x = dc.x + (h / 2);
	maxw = dc.w - h;
	if (maxw <= 0)
		return;

	/* Shorten text if necessary using binary search instead of O(N) calls. */
	len = MIN(olen, (int)sizeof(buf));
	if (textnw(text, len) > maxw) {
		int lo = 0, hi = len;
		while (lo < hi) {
			int mid = lo + (hi - lo + 1) / 2;
			if (textnw(text, mid) <= maxw)
				lo = mid;
			else
				hi = mid - 1;
		}
		len = lo;
		/* Do not split a multi-byte UTF-8 sequence. */
		while (len > 0 && ((unsigned char)text[len] & 0xC0) == 0x80)
			len--;
	}

	if (!len)
		return;

	memcpy(buf, text, len);
	if (len < olen) {
		for (i = len, j = strlen(titletrim); j && i;
		     buf[--i] = titletrim[--j])
			;
	}

	XftDrawStringUtf8(dc.xftdraw, &col[ColFG], dc.font.xfont, x, y, (XftChar8 *) buf, len);
}

void *
ecalloc(size_t n, size_t size)
{
	void *p;

	if (!(p = calloc(n, size)))
		die("%s: cannot calloc\n", argv0);
	return p;
}

void *
erealloc(void *o, size_t size)
{
	void *p;

	if (!(p = realloc(o, size)))
		die("%s: cannot realloc\n", argv0);
	return p;
}

void
expose(const XEvent *e)
{
	const XExposeEvent *ev = &e->xexpose;

	if (ev->count == 0 && win == ev->window)
		requestdrawbar();
}

void
focus(int c)
{
	char buf[BUFSIZ] = "tabbed-"VERSION" ::";
	size_t i, n;
	XWMHints* wmh;
	XWMHints* win_wmh;

	/* If c, sel and clients are -1, raise tabbed-win itself */
	if (nclients == 0) {
		cmd[cmd_append_pos] = NULL;
		for(i = 0, n = strlen(buf); cmd[i] && n < sizeof(buf); i++)
			n += snprintf(&buf[n], sizeof(buf) - n, " %s", cmd[i]);

		xsettitle(win, buf);
		XRaiseWindow(dpy, win);

		return;
	}

	if (c < 0 || c >= nclients)
		return;

	if (clients[c]->w != ww || clients[c]->h != wh - bh)
		resize(c, ww, wh - bh);
	XRaiseWindow(dpy, clients[c]->win);
	XSetInputFocus(dpy, clients[c]->win, RevertToParent, CurrentTime);
	sendxembed(c, XEMBED_FOCUS_IN, XEMBED_FOCUS_CURRENT, 0, 0);
	sendxembed(c, XEMBED_WINDOW_ACTIVATE, 0, 0, 0);
	xsettitle(win, clients[c]->name);

	if (sel != c) {
		lastsel = sel;
		sel = c;
	}

	if (clients[c]->urgent && (wmh = XGetWMHints(dpy, clients[c]->win))) {
		wmh->flags &= ~XUrgencyHint;
		XSetWMHints(dpy, clients[c]->win, wmh);
		clients[c]->urgent = False;
		XFree(wmh);

		/*
		 * gnome-shell will not stop notifying us about urgency,
		 * if we clear only the client hint and don't clear the
		 * hint from the main container window
		 */
		if ((win_wmh = XGetWMHints(dpy, win))) {
			win_wmh->flags &= ~XUrgencyHint;
			XSetWMHints(dpy, win, win_wmh);
			XFree(win_wmh);
		}
	}

	requestdrawbar();
}

void
focusin(const XEvent *e)
{
	const XFocusChangeEvent *ev = &e->xfocus;
	int dummy;
	Window focused;

	if (ev->mode != NotifyUngrab) {
		XGetInputFocus(dpy, &focused, &dummy);
		if (focused == win)
			focus(sel);
	}
}

void
focusonce(const Arg *arg)
{
	nextfocus = True;
}

void
focusurgent(const Arg *arg)
{
	int c;

	if (sel < 0)
		return;

	for (c = (sel + 1) % nclients; c != sel; c = (c + 1) % nclients) {
		if (clients[c]->urgent) {
			focus(c);
			return;
		}
	}
}

void
fullscreen(const Arg *arg)
{
	XEvent e;

	e.type = ClientMessage;
	e.xclient.window = win;
	e.xclient.message_type = wmatom[WMState];
	e.xclient.format = 32;
	e.xclient.data.l[0] = 2;
	e.xclient.data.l[1] = wmatom[WMFullscreen];
	e.xclient.data.l[2] = 0;
	XSendEvent(dpy, root, False, SubstructureNotifyMask, &e);
}

char *
getatom(int a)
{
	static char buf[BUFSIZ];
	Atom adummy;
	int idummy;
	unsigned long ldummy;
	unsigned char *p = NULL;

	XGetWindowProperty(dpy, win, wmatom[a], 0L, BUFSIZ, False, XA_STRING,
	                   &adummy, &idummy, &ldummy, &ldummy, &p);
	if (p)
		strncpy(buf, (char *)p, LENGTH(buf)-1);
	else
		buf[0] = '\0';
	XFree(p);

	return buf;
}

int
getclient(Window w)
{
	int i;

	for (i = 0; i < nclients; i++) {
		if (clients[i]->win == w)
			return i;
	}

	return -1;
}

XftColor
getcolor(const char *colstr)
{
	XftColor color;

	if (!XftColorAllocName(dpy, DefaultVisual(dpy, screen), DefaultColormap(dpy, screen), colstr, &color))
		die("%s: cannot allocate color '%s'\n", argv0, colstr);

	return color;
}

int
getfirsttab(void)
{
	int cc, ret;

	if (sel < 0)
		return 0;

	cc = ww / tabwidth;
	if (nclients > cc)
		cc = (ww - TEXTW(before) - TEXTW(after)) / tabwidth;

	ret = sel - cc / 2 + (cc + 1) % 2;
	return ret < 0 ? 0 :
	       ret + cc > nclients ? MAX(0, nclients - cc) :
	       ret;
}

Bool
gettextprop(Window w, Atom atom, char *text, unsigned int size)
{
	char **list = NULL;
	int n;
	XTextProperty name;

	if (!text || size == 0)
		return False;

	text[0] = '\0';
	XGetTextProperty(dpy, w, &name, atom);
	if (!name.nitems)
		return False;

	if (name.encoding == XA_STRING) {
		strncpy(text, (char *)name.value, size - 1);
	} else if (XmbTextPropertyToTextList(dpy, &name, &list, &n) >= Success
	           && n > 0 && *list) {
		strncpy(text, *list, size - 1);
		XFreeStringList(list);
	}
	text[size - 1] = '\0';
	XFree(name.value);

	return True;
}

void
initfont(const char *fontstr)
{
	if (!(dc.font.xfont = XftFontOpenName(dpy, screen, fontstr))
	    && !(dc.font.xfont = XftFontOpenName(dpy, screen, "fixed")))
		die("error, cannot load font: '%s'\n", fontstr);

	dc.font.ascent = dc.font.xfont->ascent;
	dc.font.descent = dc.font.xfont->descent;
	dc.font.height = dc.font.ascent + dc.font.descent;
}

Bool
isprotodel(int c)
{
	int i, n;
	Atom *protocols;
	Bool ret = False;

	if (XGetWMProtocols(dpy, clients[c]->win, &protocols, &n)) {
		for (i = 0; !ret && i < n; i++) {
			if (protocols[i] == wmatom[WMDelete])
				ret = True;
		}
		XFree(protocols);
	}

	return ret;
}

void
keypress(const XEvent *e)
{
	const XKeyEvent *ev = &e->xkey;
	unsigned int i;
	KeySym keysym;

	keysym = XkbKeycodeToKeysym(dpy, (KeyCode)ev->keycode, 0, 0);
	for (i = 0; i < LENGTH(keys); i++) {
		if (keysym == keys[i].keysym &&
		    CLEANMASK(keys[i].mod) == CLEANMASK(ev->state) &&
		    keys[i].func)
			keys[i].func(&(keys[i].arg));
	}
}

void
killclient(const Arg *arg)
{
	XEvent ev;

	if (sel < 0)
		return;

	if (isprotodel(sel) && !clients[sel]->closed) {
		ev.type = ClientMessage;
		ev.xclient.window = clients[sel]->win;
		ev.xclient.message_type = wmatom[WMProtocols];
		ev.xclient.format = 32;
		ev.xclient.data.l[0] = wmatom[WMDelete];
		ev.xclient.data.l[1] = CurrentTime;
		XSendEvent(dpy, clients[sel]->win, False, NoEventMask, &ev);
		clients[sel]->closed = True;
	} else {
		XKillClient(dpy, clients[sel]->win);
	}
}

void
manage(Window w)
{
	updatenumlockmask();
	{
		int i, j, nextpos;
		unsigned int modifiers[] = { 0, LockMask, numlockmask,
		                             numlockmask | LockMask };
		KeyCode code;
		Client *c;
		XEvent e;

		XWithdrawWindow(dpy, w, 0);
		XReparentWindow(dpy, w, win, 0, bh);
		XSelectInput(dpy, w, PropertyChangeMask |
		             StructureNotifyMask | EnterWindowMask);

		for (i = 0; i < LENGTH(keys); i++) {
			if ((code = XKeysymToKeycode(dpy, keys[i].keysym))) {
				for (j = 0; j < LENGTH(modifiers); j++) {
					XGrabKey(dpy, code, keys[i].mod |
					         modifiers[j], w, True,
					         GrabModeAsync, GrabModeAsync);
				}
			}
		}

		c = ecalloc(1, sizeof *c);
		c->win = w;
		c->w = -1;
		c->h = -1;
    c->pid = get_client_pid(w);
    c->spid = -1;
    c->cpid = -1;
    c->summary[0] = '\0';

		nclients++;
		clients = erealloc(clients, sizeof(Client *) * nclients);

		if(npisrelative) {
			nextpos = sel + newposition;
		} else {
			if (newposition < 0)
				nextpos = nclients - newposition;
			else
				nextpos = newposition;
		}
		if (nextpos >= nclients)
			nextpos = nclients - 1;
		if (nextpos < 0)
			nextpos = 0;

		if (nclients > 1 && nextpos < nclients - 1)
			memmove(&clients[nextpos + 1], &clients[nextpos],
			        sizeof(Client *) * (nclients - nextpos - 1));

		clients[nextpos] = c;
		updatetitle(nextpos, False);

		XLowerWindow(dpy, w);
		XMapWindow(dpy, w);

		e.xclient.window = w;
		e.xclient.type = ClientMessage;
		e.xclient.message_type = wmatom[XEmbed];
		e.xclient.format = 32;
		e.xclient.data.l[0] = CurrentTime;
		e.xclient.data.l[1] = XEMBED_EMBEDDED_NOTIFY;
		e.xclient.data.l[2] = 0;
		e.xclient.data.l[3] = win;
		e.xclient.data.l[4] = 0;
		XSendEvent(dpy, root, False, NoEventMask, &e);

		/* Adjust sel before focus does set it to lastsel. */
		if (sel >= nextpos)
			sel++;
		focus(nextfocus ? nextpos :
		      sel < 0 ? 0 :
		      sel);
		nextfocus = foreground;
	}
}

void
maprequest(const XEvent *e)
{
	const XMapRequestEvent *ev = &e->xmaprequest;

	/* Never re-adopt a window we just handed to another instance: its
	 * MapRequest may have been queued before we let go. */
	if (ev->window == lastdetached)
		return;

	if (getclient(ev->window) < 0)
		manage(ev->window);
}

void
move(const Arg *arg)
{
	if (arg->i >= 0 && arg->i < nclients)
		focus(arg->i);
}

void
movetab(const Arg *arg)
{
	int c;
	Client *new;

	if (sel < 0)
		return;

	c = (sel + arg->i) % nclients;
	if (c < 0)
		c += nclients;

	if (c == sel)
		return;

	new = clients[sel];
	if (sel < c)
		memmove(&clients[sel], &clients[sel+1],
		        sizeof(Client *) * (c - sel));
	else
		memmove(&clients[c+1], &clients[c],
		        sizeof(Client *) * (sel - c));
	clients[c] = new;
	sel = c;

	requestdrawbar();
}

void
propertynotify(const XEvent *e)
{
	const XPropertyEvent *ev = &e->xproperty;
	XWMHints *wmh;
	int c;
	char* selection = NULL;
	Arg arg;

	if (ev->state == PropertyNewValue && ev->atom == wmatom[WMSelectTab]) {
		selection = getatom(WMSelectTab);
		if (!strncmp(selection, "0x", 2)) {
			arg.i = getclient(strtoul(selection, NULL, 0));
			move(&arg);
		} else {
			cmd[cmd_append_pos] = selection;
			arg.v = cmd;
			spawn(&arg);
		}
	} else if (ev->state == PropertyNewValue && ev->atom == XA_WM_HINTS &&
	           (c = getclient(ev->window)) > -1 &&
	           (wmh = XGetWMHints(dpy, clients[c]->win))) {
		if (wmh->flags & XUrgencyHint) {
			XFree(wmh);
			wmh = XGetWMHints(dpy, win);
			if (c != sel) {
				if (urgentswitch && wmh &&
				    !(wmh->flags & XUrgencyHint)) {
					/* only switch, if tabbed was focused
					 * since last urgency hint if WMHints
					 * could not be received,
					 * default to no switch */
					focus(c);
				} else {
					/* if no switch should be performed,
					 * mark tab as urgent */
					clients[c]->urgent = True;
					requestdrawbar();
				}
			}
			if (wmh && !(wmh->flags & XUrgencyHint)) {
				/* update tabbed urgency hint
				 * if not set already */
				wmh->flags |= XUrgencyHint;
				XSetWMHints(dpy, win, wmh);
			}
		}
		XFree(wmh);
	} else if (ev->state != PropertyDelete && ev->atom == XA_WM_NAME &&
	           (c = getclient(ev->window)) > -1) {
		updatetitle(c, True);
	}
}

void
resize(int c, int w, int h)
{
	XConfigureEvent ce;
	XWindowChanges wc;

	ce.x = 0;
	ce.y = wc.y = bh;
	ce.width = wc.width = w;
	ce.height = wc.height = h;
	ce.type = ConfigureNotify;
	ce.display = dpy;
	ce.event = clients[c]->win;
	ce.window = clients[c]->win;
	ce.above = None;
	ce.override_redirect = False;
	ce.border_width = 0;

	XConfigureWindow(dpy, clients[c]->win, CWY | CWWidth | CWHeight, &wc);
	XSendEvent(dpy, clients[c]->win, False, StructureNotifyMask,
	           (XEvent *)&ce);
	clients[c]->w = w;
	clients[c]->h = h;
}

void
rotate(const Arg *arg)
{
  update_summary = False;
	int nsel = -1;

	if (sel < 0) {
		update_summary = True;
		return;
	}

	if (arg->i == 0) {
		if (lastsel > -1)
			focus(lastsel);
	} else if (sel > -1) {
		/* Rotating in an arg->i step around the clients. */
		nsel = sel + arg->i;
		while (nsel >= nclients)
			nsel -= nclients;
		while (nsel < 0)
			nsel += nclients;
		focus(nsel);
	}
  update_summary = True;
}

void
run(void)
{
	XEvent ev;

	/* main event loop */
	drawbar();
	if (doinitspawn == True)
		spawn(NULL);

	in_event_loop = True;
	while (running) {
		XNextEvent(dpy, &ev);
		do {
			if (handler[ev.type])
				(handler[ev.type])(&ev); /* call handler */
		} while (running && XPending(dpy) && (XNextEvent(dpy, &ev), 1));
		if (running && bar_dirty)
			drawbar();
	}
	in_event_loop = False;
}

void
sendxembed(int c, long msg, long detail, long d1, long d2)
{
	XEvent e = { 0 };

	e.xclient.window = clients[c]->win;
	e.xclient.type = ClientMessage;
	e.xclient.message_type = wmatom[XEmbed];
	e.xclient.format = 32;
	e.xclient.data.l[0] = CurrentTime;
	e.xclient.data.l[1] = msg;
	e.xclient.data.l[2] = detail;
	e.xclient.data.l[3] = d1;
	e.xclient.data.l[4] = d2;
	XSendEvent(dpy, clients[c]->win, False, NoEventMask, &e);
}

void
setcmd(int argc, char *argv[], int replace)
{
	int i;

	cmd = ecalloc(argc + 3, sizeof(*cmd));
	if (argc == 0)
		return;
	for (i = 0; i < argc; i++)
		cmd[i] = argv[i];
	cmd[replace > 0 ? replace : argc] = winid;
	cmd_append_pos = argc + !replace;
	cmd[cmd_append_pos] = cmd[cmd_append_pos + 1] = NULL;
}

void
setup(void)
{
	int bitm, tx, ty, tw, th, dh, dw, isfixed;
	XWMHints *wmh;
	XClassHint class_hint;
	XSizeHints *size_hint;
	struct sigaction sa;

	/* do not transform children into zombies when they terminate */
	sigemptyset(&sa.sa_mask);
#ifdef __CYGWIN__
	sa.sa_flags = SA_NOCLDSTOP | SA_RESTART;
#else
	sa.sa_flags = SA_NOCLDSTOP | SA_NOCLDWAIT | SA_RESTART;
#endif
	sa.sa_handler = SIG_IGN;
	sigaction(SIGCHLD, &sa, NULL);

	/* clean up any zombies that might have been inherited */
	while (waitpid(-1, NULL, WNOHANG) > 0);

	/* init screen */
	screen = DefaultScreen(dpy);
	root = RootWindow(dpy, screen);
	initfont(font);
	bh = dc.h = dc.font.height + 2;

	/* init atoms */
	wmatom[WMDelete] = XInternAtom(dpy, "WM_DELETE_WINDOW", False);
	wmatom[WMFullscreen] = XInternAtom(dpy, "_NET_WM_STATE_FULLSCREEN",
	                                   False);
	wmatom[WMName] = XInternAtom(dpy, "_NET_WM_NAME", False);
	wmatom[WMProtocols] = XInternAtom(dpy, "WM_PROTOCOLS", False);
	wmatom[WMSelectTab] = XInternAtom(dpy, "_TABBED_SELECT_TAB", False);
	wmatom[WMState] = XInternAtom(dpy, "_NET_WM_STATE", False);
	wmatom[XEmbed] = XInternAtom(dpy, "_XEMBED", False);
  wmatom[WMPID] = XInternAtom(dpy, "_NET_WM_PID", False);

  uid = geteuid();

	/* init appearance */
	wx = 0;
	wy = 0;
	ww = 800;
	wh = 600;
	isfixed = 0;

	if (geometry) {
		tx = ty = tw = th = 0;
		bitm = XParseGeometry(geometry, &tx, &ty, (unsigned *)&tw,
		                      (unsigned *)&th);
		if (bitm & XValue)
			wx = tx;
		if (bitm & YValue)
			wy = ty;
		if (bitm & WidthValue)
			ww = tw;
		if (bitm & HeightValue)
			wh = th;
		if (bitm & XNegative && wx == 0)
			wx = -1;
		if (bitm & YNegative && wy == 0)
			wy = -1;
		if (bitm & (HeightValue | WidthValue))
			isfixed = 1;

		dw = DisplayWidth(dpy, screen);
		dh = DisplayHeight(dpy, screen);
		if (wx < 0)
			wx = dw + wx - ww - 1;
		if (wy < 0)
			wy = dh + wy - wh - 1;
	}

	dc.norm[ColBG] = getcolor(normbgcolor);
	dc.norm[ColFG] = getcolor(normfgcolor);
	dc.sel[ColBG] = getcolor(selbgcolor);
	dc.sel[ColFG] = getcolor(selfgcolor);
	dc.urg[ColBG] = getcolor(urgbgcolor);
	dc.urg[ColFG] = getcolor(urgfgcolor);
	dc.dw = MAX(ww, 1);
	dc.dh = MAX(bh, 1);
	dc.drawable = XCreatePixmap(dpy, root, dc.dw, dc.dh,
	                            DefaultDepth(dpy, screen));
	dc.xftdraw = XftDrawCreate(dpy, dc.drawable, DefaultVisual(dpy, screen),
	                           DefaultColormap(dpy, screen));
	dc.gc = XCreateGC(dpy, root, 0, 0);

	win = XCreateSimpleWindow(dpy, root, wx, wy, ww, wh, 0,
	                          dc.norm[ColFG].pixel, dc.norm[ColBG].pixel);
	XMapRaised(dpy, win);
	XSelectInput(dpy, win, SubstructureNotifyMask | FocusChangeMask |
	             ButtonPressMask | ExposureMask | KeyPressMask |
	             PropertyChangeMask | StructureNotifyMask |
	             SubstructureRedirectMask);
	xerrorxlib = XSetErrorHandler(xerror);

	/* DEBUG: set TABBED_XSYNC=1 to report X errors synchronously, so the
	 * error handler fires on the exact request that caused them. */
	if (getenv("TABBED_XSYNC"))
		XSynchronize(dpy, True);

	class_hint.res_name = wmname;
	class_hint.res_class = "tabbed";
	XSetClassHint(dpy, win, &class_hint);

	size_hint = XAllocSizeHints();
	if (!isfixed) {
		size_hint->flags = PSize | PMinSize;
		size_hint->height = wh;
		size_hint->width = ww;
		size_hint->min_height = bh + 1;
	} else {
		size_hint->flags = PMaxSize | PMinSize;
		size_hint->min_width = size_hint->max_width = ww;
		size_hint->min_height = size_hint->max_height = wh;
	}
	wmh = XAllocWMHints();
	XSetWMProperties(dpy, win, NULL, NULL, NULL, 0, size_hint, wmh, NULL);
	XFree(size_hint);
	XFree(wmh);

	XSetWMProtocols(dpy, win, &wmatom[WMDelete], 1);

	snprintf(winid, sizeof(winid), "%lu", win);
	setenv("XEMBED", winid, 1);

	nextfocus = foreground;
	focus(-1);
}

/* Absolute path to this binary, so detachtab() can re-exec us even when we
 * were started as a relative "./tabbed". Falls back to argv0, which execvp
 * will PATH-search. This file already hard-depends on Linux /proc (see
 * getcwd_by_pid, find_child_pid), so this adds no new constraint. */
char *
selfpath(void)
{
	static char buf[PATH_MAX];
	static const char deleted[] = " (deleted)";
	ssize_t n;

	n = readlink("/proc/self/exe", buf, sizeof(buf) - 1);
	if (n > 0) {
		buf[n] = '\0'; /* readlink does not NUL-terminate */
		/* an unlinked binary reads back as "<path> (deleted)" */
		if (n > (ssize_t)sizeof(deleted) - 1 &&
		    !strcmp(buf + n - (sizeof(deleted) - 1), deleted))
			buf[n - (sizeof(deleted) - 1)] = '\0';
		if (access(buf, X_OK) == 0)
			return buf;
	}

	return argv0;
}

void
spawn(const Arg *arg)
{
	spawnpid(arg);
}

/* As spawn(), but reports whether the fork succeeded. spawn() keeps its
 * void(const Arg *) signature because keys[] depends on it. */
pid_t
spawnpid(const Arg *arg)
{
	struct sigaction sa;
	pid_t pid;

	if ((pid = fork()) == 0) {
		if(dpy)
			close(ConnectionNumber(dpy));

		setsid();

		sigemptyset(&sa.sa_mask);
		sa.sa_flags = 0;
		sa.sa_handler = SIG_DFL;
		sigaction(SIGCHLD, &sa, NULL);

		if (arg && arg->v) {
			execvp(((char **)arg->v)[0], (char **)arg->v);
			fprintf(stderr, "%s: execvp %s", argv0,
			        ((char **)arg->v)[0]);
		} else {
			cmd[cmd_append_pos] = NULL;
			execvp(cmd[0], cmd);
			fprintf(stderr, "%s: execvp %s", argv0, cmd[0]);
		}
		perror(" failed");
		exit(0);
	}
	return pid;
}

int
textnw(const char *text, unsigned int len)
{
	XGlyphInfo ext;
	XftTextExtentsUtf8(dpy, dc.font.xfont, (XftChar8 *) text, len, &ext);
	return ext.xOff;
}

void
toggle(const Arg *arg)
{
    *(Bool*) arg->v = !*(Bool*) arg->v;
}

void
unmanage(int c)
{
	if (c < 0 || c >= nclients) {
		requestdrawbar();
		return;
	}

	if (!nclients)
		return;

	if (c == 0) {
		/* First client. */
		nclients--;
		free(clients[0]);
		memmove(&clients[0], &clients[1], sizeof(Client *) * nclients);
	} else if (c == nclients - 1) {
		/* Last client. */
		nclients--;
		free(clients[c]);
		clients = erealloc(clients, sizeof(Client *) * nclients);
	} else {
		/* Somewhere inbetween. */
		free(clients[c]);
		memmove(&clients[c], &clients[c+1],
		        sizeof(Client *) * (nclients - (c + 1)));
		nclients--;
	}

	if (nclients <= 0) {
		lastsel = sel = -1;

		if (closelastclient)
			running = False;
		else if (fillagain && running)
			spawn(NULL);
		requestdrawbar();
	} else {
		if (lastsel >= nclients)
			lastsel = nclients - 1;
		else if (lastsel > c)
			lastsel--;

		if (c == sel && lastsel >= 0) {
			focus(lastsel);
		} else {
			if (sel > c)
				sel--;
			if (sel >= nclients)
				sel = nclients - 1;

			focus(sel);
		}
	}
}

void
unmapnotify(const XEvent *e)
{
	const XUnmapEvent *ev = &e->xunmap;
	int c;

	if ((c = getclient(ev->window)) > -1)
		unmanage(c);
}

void
updatenumlockmask(void)
{
	unsigned int i, j;
	XModifierKeymap *modmap;

	numlockmask = 0;
	modmap = XGetModifierMapping(dpy);
	for (i = 0; i < 8; i++) {
		for (j = 0; j < modmap->max_keypermod; j++) {
			if (modmap->modifiermap[i * modmap->max_keypermod + j]
			    == XKeysymToKeycode(dpy, XK_Num_Lock))
				numlockmask = (1 << i);
		}
	}
	XFreeModifiermap(modmap);
}

void
updatetitle(int c, Bool redraw)
{
	char newname[sizeof(clients[c]->name)];
	char oldsummary[sizeof(clients[c]->summary)];

	if (!gettextprop(clients[c]->win, wmatom[WMName], newname, sizeof(newname)))
		gettextprop(clients[c]->win, XA_WM_NAME, newname, sizeof(newname));
	if (strcmp(clients[c]->name, newname) == 0)
		return;
	memcpy(clients[c]->name, newname, sizeof(newname));
	if (sel == c)
		xsettitle(win, clients[c]->name);
	if (!redraw)
		return;
	/*
	 * Tab labels show summary when available, falling back to name. Only
	 * redraw the bar if the visible label for this tab actually changed.
	 */
	strncpy(oldsummary, clients[c]->summary, sizeof(oldsummary) - 1);
	oldsummary[sizeof(oldsummary) - 1] = '\0';
	update_client_summary(clients[c], False);
	if (!clients[c]->summary[0] || strcmp(oldsummary, clients[c]->summary) != 0)
		requestdrawbar();
}

/* There's no way to check accesses to destroyed windows, thus those cases are
 * ignored (especially on UnmapNotify's).  Other types of errors call Xlibs
 * default error handler, which may call exit.  */
int
xerror(Display *dpy, XErrorEvent *ee)
{
	if (ee->error_code == BadWindow
	    || (ee->request_code == X_SetInputFocus &&
	        ee->error_code == BadMatch)
	    || (ee->request_code == X_PolyText8 &&
	        ee->error_code == BadDrawable)
	    || (ee->request_code == X_PolyFillRectangle &&
	        ee->error_code == BadDrawable)
	    || (ee->request_code == X_PolySegment &&
	        ee->error_code == BadDrawable)
	    || (ee->request_code == X_ConfigureWindow &&
	        ee->error_code == BadMatch)
	    || (ee->request_code == X_GrabButton &&
	        ee->error_code == BadAccess)
	    || (ee->request_code == X_GrabKey &&
	        ee->error_code == BadAccess)
	    || (ee->request_code == X_CopyArea &&
	        ee->error_code == BadDrawable))
		return 0;

	fprintf(stderr, "%s: fatal error: request code=%d, error code=%d\n",
	        argv0, ee->request_code, ee->error_code);
	return xerrorxlib(dpy, ee); /* may call exit */
}

void
xsettitle(Window w, const char *str)
{
	XTextProperty xtp;

	if (w == win && str && strcmp(cur_wintitle, str) == 0)
		return;

	if (XmbTextListToTextProperty(dpy, (char **)&str, 1,
	    XUTF8StringStyle, &xtp) == Success) {
		XSetTextProperty(dpy, w, &xtp, wmatom[WMName]);
		XSetTextProperty(dpy, w, &xtp, XA_WM_NAME);
		XFree(xtp.value);
		if (w == win && str) {
			strncpy(cur_wintitle, str, sizeof(cur_wintitle) - 1);
			cur_wintitle[sizeof(cur_wintitle) - 1] = '\0';
		}
	}
}

void
usage(void)
{
	die("usage: %s [-cdfksv] [-a winid] [-g geometry] [-n name]\n"
	    "       [-p [s+/-]pos] [-r narg] [-o color] [-O color]\n"
	    "       [-t color] [-T color] [-u color] [-U color] command...\n",
	    argv0);
}

int
main(int argc, char *argv[])
{
	Bool detach = False;
	int replace = 0, i;
	char *pstr, *end;

	/* ARGBEGIN parses in place (arg.h:24,26 do argv[0]++, which rewrites the
	 * array element), so the original option strings are unreachable
	 * afterwards. Snapshot the pointers now; detachtab() rebuilds our
	 * invocation from them. argv0 is set here too because ecalloc's die()
	 * formats with it and ARGBEGIN has not assigned it yet. */
	argv0 = argv[0];
	origargc = argc;
	origargv = ecalloc(argc + 1, sizeof *origargv);
	for (i = 0; i < argc; i++)
		origargv[i] = argv[i];

	ARGBEGIN {
	case 'a':
		adoptwin = strtoul(EARGF(usage()), &end, 0);
		if (*end != '\0' || adoptwin == None)
			usage();
		doinitspawn = False;
		break;
	case 'c':
		closelastclient = True;
		fillagain = False;
		break;
	case 'd':
		detach = True;
		break;
	case 'f':
		fillagain = True;
		break;
	case 'g':
		geometry = EARGF(usage());
		break;
	case 'k':
		killclientsfirst = True;
		break;
	case 'n':
		wmname = EARGF(usage());
		break;
	case 'O':
		normfgcolor = EARGF(usage());
		break;
	case 'o':
		normbgcolor = EARGF(usage());
		break;
	case 'p':
		pstr = EARGF(usage());
		if (pstr[0] == 's') {
			npisrelative = True;
			newposition = atoi(&pstr[1]);
		} else {
			newposition = atoi(pstr);
		}
		break;
	case 'r':
		replace = atoi(EARGF(usage()));
		break;
	case 's':
		doinitspawn = False;
		break;
	case 'T':
		selfgcolor = EARGF(usage());
		break;
	case 't':
		selbgcolor = EARGF(usage());
		break;
	case 'U':
		urgfgcolor = EARGF(usage());
		break;
	case 'u':
		urgbgcolor = EARGF(usage());
		break;
	case 'v':
		die("tabbed-"VERSION", © 2009-2016 tabbed engineers, "
		    "see LICENSE for details.\n");
		break;
	default:
		usage();
		break;
	} ARGEND;

	if (argc < 1) {
		doinitspawn = False;
		fillagain = False;
	}

	setcmd(argc, argv, replace);

	if (!setlocale(LC_CTYPE, "") || !XSupportsLocale())
		fprintf(stderr, "%s: no locale support\n", argv0);
	if (!(dpy = XOpenDisplay(NULL)))
		die("%s: cannot open display\n", argv0);

	setup();
	if (adoptwin != None)
		adopt(adoptwin);
	fflush(NULL);

	if (detach) {
		if (fork() == 0) {
			fclose(stdout);
		} else {
			if (dpy)
				close(ConnectionNumber(dpy));
			return EXIT_SUCCESS;
		}
	}

	run();
	cleanup();
	XCloseDisplay(dpy);

	return EXIT_SUCCESS;
}

pid_t get_client_pid(Window w)
{
  pid_t pid = -1;
  Atom actualType;
  int actualFormat;
  unsigned long nitems, bytesAfter;
  unsigned char *prop;
  if (XGetWindowProperty(dpy, w, wmatom[WMPID], 0, 1, False, XA_CARDINAL,
        &actualType, &actualFormat, &nitems, &bytesAfter, &prop) == Success && prop) {
    if (nitems > 0)
      pid = (pid_t)(*((unsigned long *)prop));
    XFree(prop);
  }
  return pid;
}

size_t 
ssplit(char* str, const char* sep, char** segs)
{
  char* rest = NULL;
  char* token;
  size_t i = 0;
  for (token = strtok_r(str, sep, &rest); 
       token != NULL; 
       token = strtok_r(NULL, sep, &rest), ++i)
  {
    segs[i] = token;
  }
  return i;
}

Bool
is_ppid_match(const char* f, pid_t ppid)
{
  Bool match = False;
  FILE* fp = fopen(f, "r");
  if (fp == NULL) {
    return False;
  }
  
  size_t MAX_LEN = 4096;
  char buffer[MAX_LEN];
  while (fgets(buffer, MAX_LEN, fp))
  {
    size_t startpos = 0;
    for (; startpos < MAX_LEN; ++startpos) {
      if (buffer[startpos] != ' ') {
        break;
      }
    }
    if (startpos > MAX_LEN - 5) {
      continue;
    }
    if (strncmp(buffer+startpos, "PPid:", 5) == 0) {
      pid_t line_pid = 0;
      for (size_t i=startpos+5; i < MAX_LEN && buffer[i] != '\0'; ++i) {
        char d = buffer[i];
        if (d == '\n' || d == '\r') {
          if (line_pid == ppid) {
            match = True;
          }
          break;
        }
        if (d >= '0' && d <= '9') {
          line_pid = line_pid * 10 + (d - '0');
        }
      }
      break;
    }
  }
  fclose(fp);
  return match;
}

/* Slow path: scan all of /proc for the lowest-PID process of ours whose
 * parent is ppid. */
static pid_t
find_child_pid_scan(pid_t ppid)
{
  char path_buffer[4096];
  struct dirent* ep;
  struct stat path_stat;
  DIR* dp = opendir("/proc");
  if (dp != NULL) {
    while ((ep = readdir(dp)) != NULL) {
      if (ep->d_name[0] < '0' || ep->d_name[0] > '9') {
        continue;
      }
      sprintf(path_buffer, "/proc/%s", ep->d_name);
      if (stat(path_buffer, &path_stat) != 0)
        continue; /* process exited meanwhile */
      if (path_stat.st_uid == uid && S_ISDIR(path_stat.st_mode)) {
        sprintf(path_buffer, "/proc/%s/status", ep->d_name);
        if (is_ppid_match(path_buffer, ppid) == True) {
          const char* cpid_str = ep->d_name;
          size_t len = strlen(cpid_str);
          pid_t cpid = 0;
          for (size_t i=0; i<len; ++i) {
            char d = cpid_str[i];
            if (d >= '0' && d <= '9') {
              cpid = cpid * 10 + (d - '0');
            }
          }
          closedir(dp);
          return cpid;
        }
      }
    }
    closedir(dp); /* was missing: one leaked fd per call */
  }
  return -1;
}

/* The lowest-PID child of ppid that we own, or -1 (the same answer the
 * /proc scan gives, as /proc lists PIDs in ascending order).
 *
 * This runs for every visible tab on every tab-bar redraw, i.e. on each
 * title change or tab switch. Scanning /proc stat()ed every process on the
 * host (12k on a shared server: ~75 ms per call), so read the kernel's
 * per-thread children lists instead (/proc/PID/task/TID/children, Linux
 * 3.5+ with CONFIG_PROC_CHILDREN) and only fall back to the scan without
 * them. */
pid_t
find_child_pid(pid_t ppid)
{
  char path[64];
  DIR* tasks;
  FILE* fp;
  struct dirent* t;
  struct stat st;
  pid_t best = -1;
  long c;
  Bool have_lists = False;

  snprintf(path, sizeof path, "/proc/%d/task", (int)ppid);
  if (!(tasks = opendir(path)))
    return -1; /* no such process: it has no children either */
  while ((t = readdir(tasks)) != NULL) {
    if (t->d_name[0] < '0' || t->d_name[0] > '9')
      continue;
    snprintf(path, sizeof path, "/proc/%d/task/%.16s/children", (int)ppid, t->d_name);
    if (!(fp = fopen(path, "r")))
      continue;
    have_lists = True;
    while (fscanf(fp, "%ld", &c) == 1) {
      if (best != -1 && c >= best)
        continue;
      snprintf(path, sizeof path, "/proc/%ld", c);
      if (stat(path, &st) == 0 && st.st_uid == uid && S_ISDIR(st.st_mode))
        best = (pid_t)c;
    }
    fclose(fp);
  }
  closedir(tasks);
  return have_lists ? best : find_child_pid_scan(ppid);
}

void 
get_cmd_from_pid(pid_t pid, char* cmd)
{
  cmd[0] = '\0';
  char path_buffer[4096];
  sprintf(path_buffer, "/proc/%d/cmdline", pid);
  FILE* fp = fopen(path_buffer, "r");
  if (fp == NULL) {
    return;
  }
  
  size_t MAX_LEN = 4096;
  char buffer[MAX_LEN];
  if (fgets(buffer, MAX_LEN, fp)) {
    char* segs[256] = {NULL};
    size_t length = ssplit(buffer, "/", segs);
    if (length > 0) {
      strcpy(cmd, segs[length-1]);
    }
  }
  fclose(fp); /* was missing: one leaked fd per call */
}

static const char* popular_shell[] = {"sh", "bash", "tcsh", "csh", "zsh", "fish"};

void 
find_child_cmd(pid_t ppid, char* cmd, pid_t* cpid, pid_t* shellpid)
{
  cmd[0] = '\0';
  *cpid = find_child_pid(ppid);
  if (*cpid == -1) {
    return;
  }
  get_cmd_from_pid(*cpid, cmd);
  if (strlen(cmd) == 0) {
    *cpid = -1;
    return;
  } else {
    Bool find_deeper = False;
    size_t i;
	  for (i = 0; i < LENGTH(popular_shell); i++) {
      if (strcmp(popular_shell[i], cmd) == 0) {
        *shellpid = *cpid;
        find_deeper = True;
        break;
      }
    }
    if (find_deeper) {
      ppid = *cpid;
      find_child_cmd(ppid, cmd, cpid, shellpid);
    }
  }
}

static char* 
getcwd_by_pid(pid_t pid) {
  char buf[32];
  char path[PATH_MAX];
  ssize_t n;
  snprintf(buf, sizeof buf, "/proc/%d/cwd", pid);
  n = readlink(buf, path, sizeof(path) - 1);
  if (n <= 0)
    return NULL;
  path[n] = '\0';
  return strdup(path);
}

static void 
get_client_summary_raw(pid_t client_pid, char* summary, 
                       pid_t* spid, pid_t* cpid)
{
  summary[0] = '\0';
  char cmd[4096] = {'\0'};
  pid_t child_pid; 
  pid_t shell_pid = -1;
  *spid = -1;
  *cpid = -1;
  find_child_cmd(client_pid, cmd, &child_pid, &shell_pid);
  if (child_pid != -1) {
    char* child_cwd = getcwd_by_pid(child_pid);
    *spid = shell_pid;
    *cpid = child_pid;
    if (child_cwd == NULL) {
      return;
    }
    if (strcmp(child_cwd, "/") == 0) {
      sprintf(summary, "%s@/", cmd);
    } else {
      char* segs[256] = {NULL};
      size_t length = ssplit(child_cwd, "/", segs);
      if (length > 0) {
        sprintf(summary, "%s@%s", cmd, segs[length-1]);
      }
    }
    free(child_cwd);
  } else if (shell_pid != -1) {
    *spid = shell_pid;
    *cpid = child_pid;
    char* child_cwd = getcwd_by_pid(shell_pid);
    if (child_cwd == NULL) {
      return;
    }
    if (strcmp(child_cwd, "/") == 0) {
      summary[0] = '/';
      summary[1] = '\0';
    } else {
      char* segs[256] = {NULL};
      size_t length = ssplit(child_cwd, "/", segs);
      if (length > 0) {
        strcpy(summary, segs[length-1]);
      }
    }
    free(child_cwd);
  }
}

static Bool 
is_cpid_ppid_match(pid_t cpid, pid_t ppid)
{
  char path_buffer[4096];
  sprintf(path_buffer, "/proc/%d/status", cpid);
  return is_ppid_match(path_buffer, ppid);
}

static Bool
is_cached_cpid_valid(pid_t cpid, pid_t ppid)
{
  if (cpid == -1) {
    return False;
  }
  return is_cpid_ppid_match(cpid, ppid);
}

void
get_shell_summary(pid_t spid, char* summary)
{
  char* child_cwd = getcwd_by_pid(spid);
  if (child_cwd == NULL) {
    summary[0] = '\0';
    return;
  }
  if (strcmp(child_cwd, "/") == 0) {
    summary[0] = '/';
    summary[1] = '\0';
  } else {
    char* segs[256] = {NULL};
    size_t length = ssplit(child_cwd, "/", segs);
    if (length > 0) {
      strcpy(summary, segs[length-1]);
    }
  }
  free(child_cwd);
}

void
get_child_summary(pid_t cpid, char* summary)
{
  char cmd[4096] = {'\0'};
  get_cmd_from_pid(cpid, cmd);
  char* child_cwd = getcwd_by_pid(cpid);
  if (child_cwd == NULL) {
    summary[0] = '\0';
    return;
  }
  if (strcmp(child_cwd, "/") == 0) {
    sprintf(summary, "%s@/", cmd);
  } else {
    char* segs[256] = {NULL};
    size_t length = ssplit(child_cwd, "/", segs);
    if (length > 0) {
      sprintf(summary, "%s@%s", cmd, segs[length-1]);
    }
  }
  free(child_cwd);
}

void 
update_client_summary(Client* c, Bool force)
{
  if (update_summary == True) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    if (!force && c->summary_ts.tv_sec != 0) {
      long elapsed_ms = (now.tv_sec - c->summary_ts.tv_sec) * 1000L +
                        (now.tv_nsec - c->summary_ts.tv_nsec) / 1000000L;
      if (elapsed_ms >= 0 && elapsed_ms < 250)
        return;
    }
    c->summary_ts = now;
    if (is_cached_cpid_valid(c->spid, c->pid) == False) {
      get_client_summary_raw(c->pid, c->summary, &(c->spid), &(c->cpid));
    } else if (is_cached_cpid_valid(c->cpid, c->spid) == False) {
      pid_t cpid = find_child_pid(c->spid);
      if (cpid != c->cpid) {
        c->cpid = cpid;
        if (cpid == -1) {
          get_shell_summary(c->spid, c->summary);
        } else {
          get_child_summary(cpid, c->summary);
        }
      }
    } else {
      //printf("DEBUG: spid %d and cpid %d is valid for pid %d\n", c->spid, c->cpid, c->pid);
    }
  }
}
