import type {ClientModule} from '@docusaurus/types';

// Docusaurus scrolls to the top or the requested heading between these hooks.
export default {
  onRouteUpdate({location, previousLocation}) {
    if (location.pathname !== previousLocation?.pathname) {
      document.documentElement.removeAttribute('data-smooth-scroll');
    }
  },

  onRouteDidUpdate() {
    document.documentElement.setAttribute('data-smooth-scroll', '');
  },
} satisfies ClientModule;
