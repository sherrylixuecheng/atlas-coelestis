// Small WebXR entry point. Call requestSession only from a user gesture.
const AtlasWebXR = (() => {
  function supported(nav = navigator) {
    return typeof nav?.xr?.isSessionSupported === 'function' &&
      typeof nav.xr.requestSession === 'function';
  }

  async function canEnter(nav = navigator) {
    if (!supported(nav)) return false;
    try {
      return await nav.xr.isSessionSupported('immersive-vr');
    } catch {
      return false;
    }
  }

  function enter({nav = navigator, options} = {}) {
    if (!supported(nav)) throw new Error('WebXR is unavailable in this browser.');
    return nav.xr.requestSession('immersive-vr', options);
  }

  async function start({nav = navigator, options, onEnd, onError} = {}) {
    let session;
    try {
      session = await enter({nav, options});
    } catch (error) {
      onError?.(error);
      throw error;
    }

    let ended = false;
    let ending = null;
    function finish(event) {
      if (ended) return;
      ended = true;
      session.removeEventListener?.('end', finish);
      onEnd?.(event);
    }
    session.addEventListener('end', finish, {once: true});

    return {
      session,
      get ended() { return ended; },
      end() {
        if (ended) return Promise.resolve();
        if (ending) return ending;
        ending = Promise.resolve().then(() => session.end()).then(() => {
          finish();
        }, error => {
          ending = null;
          onError?.(error);
          throw error;
        });
        return ending;
      }
    };
  }

  return {supported, canEnter, enter, start};
})();
