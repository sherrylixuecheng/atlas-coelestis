// Read-only across views. Each store retains its original writer and conflict rules.
window.ReadingNotesBridge = (() => {
  function annotation(id) {
    try {
      const state = window.AtlasAtomicStorage?.read('atlas-observationes-v1');
      if (!state || state.error || state.legacyChanged) return null;
      const journal = JSON.parse(state.value || '{}');
      const note = journal.notes?.find(row=>row[0]===id)?.[1];
      return typeof note?.text==='string' ? note.text : '';
    } catch { return null; }
  }
  function spatial(id) {
    const state = window.AtlasAtomicStorage?.read('atlas.spatial-room.note.'+id);
    return state && !state.error && !state.legacyChanged ? state.value || '' : null;
  }
  return {annotation,spatial};
})();
