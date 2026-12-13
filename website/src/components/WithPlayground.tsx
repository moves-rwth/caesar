import React from 'react';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';

// Local documentation builds can omit the WebAssembly editor and its route.
export default function WithPlayground({children, fallback = null}: {
  children: React.ReactNode;
  fallback?: React.ReactNode;
}) {
  const {siteConfig} = useDocusaurusContext();
  return siteConfig.customFields.playground ? children : fallback;
}
