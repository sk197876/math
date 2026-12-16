(** OpenAI (2026), Lemma 4.1. Compare the Gaussian sums
    at scale s and at a positive integer multiple of s.
    The estimate is independent of that integer. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  RealCurveDerivativeUP RealCurveDerivativeLaws RealDerivativeContinuity
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  ScalarAbsoluteValueCurve FlatPolynomialPositiveDifferential
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound.
From OpenAI2026aer Require Import ContactScalar ContactFactors ContactLattice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Stretch.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation G := (@aer_contact_scalar R).
Variable l : R.
Local Notation S := (@aer_contact_symmetric R l).

Hypothesis lp : 0 < l.

(** Source for [aer_contact_block]: blueprint ct:new-periodised.
    Each term in a block is bounded by the value at its
    left endpoint. *)
Lemma aer_contact_block (s : R) (n k : nat) :
    0 < s ->
    S (n+k)%N 0 s <= S n 0 s + 2 * k%:R * G (n%:R * l) s.
Proof.
move=> sp.
elim: k=> [|k ih].
- by rewrite addn0 mulr0 mul0r addr0.
rewrite addnS (@aer_contact_symmetric_centre R l s (n+k)%N).
have nk : n%:R <= (n+k)%N.+1%:R :> R.
  by rewrite ler_nat; exact (leq_trans (leq_addr k n) (leqnSn _)).
have le := @aer_contact_scalar_order R _ _ s sp
  (mulr_ge0 (ler0n R n) (ltW lp)) (ler_wpM2r (ltW lp) nk).
have eq z : 2 * k.+1%:R * z = 2 * k%:R * z + 2 * z :> R.
  rewrite -[k.+1%:R]natr1; ring.
rewrite eq; by lra.
Qed.

(** Source for [aer_contact_stretch]: blueprint ct:new-periodised.
    Sum blocks of N terms at scale Ns. Their total is
    controlled by the original sum at scale s plus two
    central terms. *)
Lemma aer_contact_stretch (s : R) (N n : nat) :
    0 < s -> (0 < N)%N ->
    S (n*N)%N 0 (N%:R*s) <= S n 0 s + 2 * s^-1.
Proof.
move=> sp Np.
have np : 0 < N%:R :> R by rewrite ltr0n.
have tp := mulr_gt0 np sp.
have initial : G 0 (N%:R*s) <= G 0 s.
  rewrite !aer_contact_scalar_zero lef_pV2 //.
  rewrite -[s in s <= _]mul1r; apply: (ler_wpM2r (ltW sp)).
  by rewrite ler1n.
have step j :
    S (j*N)%N 0 (N%:R*s) + 2 * G (j%:R * l) s <= S j 0 s + 2 * G 0 s.
  elim: j=> [|j ih].
  - by rewrite mul0n !aer_contact_symmetric_zero mul0r lerD2r.
  rewrite mulSn addnC (@aer_contact_symmetric_centre R l s j).
  have h := @aer_contact_block (N%:R*s) (j*N)%N N tp.
  have eq : 2 * N%:R * G ((j*N)%N%:R * l) (N%:R*s) =
      2 * G (j%:R * l) s.
    rewrite natrM [j%:R * N%:R]mulrC -[N%:R * _ * l]mulrA
      (@aer_contact_scalar_scale R _ _ _ np).
    by rewrite !mulrA mulfK // gt_eqF.
  rewrite eq in h.
  by lra.
have h := step n; rewrite aer_contact_scalar_zero in h.
have pos := @aer_contact_scalar_positive R (n%:R * l) s sp.
by lra.
Qed.
End Stretch.
