export default {
  customizeTheme(theme) {
    const dark = theme.type === 'dark';
    theme.colors['editor.background'] = dark ? '#142724' : '#f0f4ef';
    for (const [scope, light, night] of [
      ['keyword.control', '#006d60', '#42c5a1'],
      ['storage.type', '#864327', '#ffc18a'],
      ['support.function', '#115891', '#8ad4ff'],
      ['entity.name.function', '#6841a2', '#d4b5ff'],
      ['string.quoted.single', '#935204', '#efbf65'],
      ['string.quoted.double', '#38621f', '#b9dd88'],
      ['keyword.operator', '#475854', '#bbd4cd'],
    ]) {
      theme.settings.push({ scope: `${scope}.soro`, settings: { foreground: dark ? night : light } });
    }
  },
};
