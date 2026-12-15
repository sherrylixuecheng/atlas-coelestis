// Journal record validation shared independently of the interface.
window.JournalData = (() => {
  const entryTypes = {
    conjecture: ['猜想','Conjecture'],
    question: ['未解问题','Open question'],
    'failed-proof': ['失败的证明尝试','Failed proof attempt'],
    counterexample: ['反例','Counterexample'],
    connection: ['理论联系','Connection between theories'],
    revision: ['改变的想法','Change of mind'],
    annotation: ['阅读批注','Reading annotation']
  };
  const referenceId = /^[A-Z]+-\d+(?:\.\d+)?$/;
  function readEntry(row) {
    if (typeof row?.id !== 'string' || !/^[\w-]+$/.test(row.id) ||
        typeof row.type !== 'string' || !Object.hasOwn(entryTypes,row.type) ||
        typeof row.title !== 'string' || typeof row.text !== 'string' ||
        !Array.isArray(row.refs) || !row.refs.every(id=>typeof id==='string' && referenceId.test(id)) ||
        typeof row.updatedAt !== 'string') return null;
    return {id:row.id,type:row.type,title:row.title,text:row.text,refs:[...new Set(row.refs)],updatedAt:row.updatedAt};
  }
  const validAnnotation = row => Array.isArray(row) && typeof row[0] === 'string' && typeof row[1]?.text === 'string';
  const hasOtherFields = (record, fields) => Object.keys(record).some(key=>!fields.includes(key));
  return {entryTypes, referenceId, readEntry, validAnnotation, hasOtherFields};
})();
