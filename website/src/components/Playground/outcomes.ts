import type {Result} from '../../../playground/api';
import Verified from '../../../../vscode-ext/images/gutter-icons/verified.svg';
import Failed from '../../../../vscode-ext/images/gutter-icons/error.svg';
import Refuted from '../../../../vscode-ext/images/gutter-icons/refuted.svg';
import Unknown from '../../../../vscode-ext/images/gutter-icons/unknown.svg';

type Outcome = {label: string; icon: typeof Verified; verified?: boolean};
export const outcomes: Record<string, Outcome> = {
  verified: {label: 'Verified', icon: Verified, verified: true},
  refuted: {label: 'Refuted', icon: Refuted},
  failed: {label: 'Verification failed', icon: Failed},
  invalid: {label: 'Invalid program', icon: Failed},
  timeout: {label: 'Timed out', icon: Unknown},
  unknown: {label: 'Unknown', icon: Unknown},
};

export function outcome({state, procedures}: Result): Outcome {
  if (!state) return {label: 'Verification interrupted', icon: Unknown};
  if (state === 'timeout' || state === 'invalid') return outcomes[state];
  if (!procedures.length) return {label: 'No procedures checked', icon: Unknown};
  if (procedures.every(p => p.result === procedures[0].result)) {
    return outcomes[procedures[0].result] ?? {label: 'Incomplete', icon: Unknown};
  }
  const verified = procedures.filter(p => p.result === 'verified').length;
  return {label: verified + ' of ' + procedures.length + ' verified', icon: Unknown};
}
