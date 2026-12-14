export default {
  customizeTheme(theme) {
    const dark = theme.type === 'dark';
    theme.colors['editor.background'] = dark ? '#111412' : '#f6f9ef';
    theme.colors['editor.foreground'] = dark ? '#edf2df' : '#1b211d';
    for (const [scope, light, night] of [
      ['keyword.control', '#426000', '#d4fa68'],
      ['storage.type', '#60429a', '#c5adff'],
      ['constant.numeric', '#60429a', '#c5adff'],
      ['support.function', '#345531', '#c4dcbb'],
      ['entity.name.function', '#60429a', '#c5adff'],
      ['string.quoted.single', '#683d88', '#debdff'],
      ['string.quoted.double', '#683d88', '#debdff'],
      ['keyword.operator', '#48564a', '#c5d1c7'],
    ]) {
      theme.settings.push({ scope: `${scope}.soro`, settings: { foreground: dark ? night : light } });
    }
  },
};
