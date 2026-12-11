(** Federer (1969), 5.2.6, p. 541. The bound against
    square-integrable tests bounds the original square norm
    of the smooth gradient. A compact cutoff tests the
    gradient itself on every smaller ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology lra.
From Federer Require Import ExtendedRealOrderTopology MeasureUP MeasureIntegralUP
  MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci
  MeasureSubsetIntegral SummableRealFunctionUP RealSubsetIntegralGraph LatticeL1ApproximationLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_total_integral_le]: the total finite
    real case of the integral comparison in Federer 2.4.4(5),
    p. 82, used on the nonnegative products in 5.2.6, p. 541. *)
Lemma elliptic_total_integral_le (R : realType) (X : choiceType)
    (nu : set X -> \bar R) (hn : is_measure nu) (f g : X -> R) (a b : R) :
  is_measure_integral nu (real_total_integrand f) a%:E ->
  is_measure_integral nu (real_total_integrand g) b%:E ->
  (forall x, f x <= g x) -> a <= b.
Proof.
move=> ha hb hab.
rewrite -lee_fin.
apply: (@measure_integral_monotone R X nu hn _ _ a%:E b%:E ha hb).
apply: (@measure_almost_everywhere_mono R X nu hn setT _ _ (measure_almost_everywhere_true hn)).
move=> x _; exists (f x)%:E,(g x)%:E; split; first exact/real_total_integrand_graph.
split; first exact/real_total_integrand_graph.
by rewrite lee_fin.
Qed.

(** Source for [elliptic_cutoff_gradient_square_bound]: the
    inference from the second weak estimate to the local
    gradient bound in Federer 5.2.6, p. 541. For a gradient
    square density s, the test using chi times the gradient
    has squared norm integral chi squared times s. *)
Theorem elliptic_cutoff_gradient_square_bound (R : realType) (X : choiceType)
    (nu : set X -> \bar R) (hn : is_measure nu)
    (B V : set X) (s chi : X -> R) (M t a b : R) :
  B `<=` V -> (forall x, 0 <= s x) -> (forall x, 0 <= chi x <= 1) ->
  (forall x, B x -> chi x = 1) -> 0 <= M -> 0 <= t ->
  is_measure_subset_integral nu B (real_total_integrand s) b%:E ->
  is_measure_subset_integral nu V (real_total_integrand (fun x => chi x * s x)) a%:E ->
  is_measure_subset_integral nu V (real_total_integrand (fun x => (chi x)^+2 * s x)) (t^+2)%:E ->
  a <= M*t -> b <= M^+2.
Proof.
move=> hBV hs hChi hOne hM ht hB hA hT hBound.
pose cut (C : set X) (f : X -> R) x := if pselect (C x) then f x else 0.
have hOn C f x : C x -> cut C f x = f x by rewrite /cut; case: pselect.
have hOff C f x : ~ C x -> cut C f x = 0 by rewrite /cut; case: pselect.
have hInt C f z := (@real_subset_integral_total R X nu C f (cut C f) z
  (hOn C f) (hOff C f)).1.
have hB' := hInt _ _ _ hB.
have hA' := hInt _ _ _ hA.
have hT' := hInt _ _ _ hT.
have hBLe : b <= a.
  apply: (elliptic_total_integral_le hn hB' hA')=> x.
  case: (pselect (B x))=> hx.
  - change (cut B s x <= cut V (fun y => chi y*s y) x).
    rewrite (hOn B s x hx) (hOn V (fun y => chi y*s y) x (@hBV x hx)).
    by rewrite (hOne x hx) mul1r.
  - change (cut B s x <= cut V (fun y => chi y*s y) x).
    rewrite (hOff B s x hx).
    case: (pselect (V x))=> hy; last by rewrite (hOff V _ x hy).
    rewrite (hOn V _ x hy).
    exact: mulr_ge0 (andP (hChi x)).1 (hs x).
have hTLe : t^+2 <= a.
  apply: (elliptic_total_integral_le hn hT' hA')=> x.
  change (cut V (fun y => (chi y)^+2*s y) x <= cut V (fun y => chi y*s y) x).
  case: (pselect (V x))=> hx; last by rewrite !hOff.
  rewrite (hOn V _ x hx) (hOn V _ x hx).
  change ((chi x)^+2*s x <= chi x*s x).
  have [hChi0 hChi1] := andP (hChi x).
  have hSquare := ler_wpM2l hChi0 hChi1.
  rewrite mulr1 -expr2 in hSquare.
  exact: (ler_wpM2r (hs x) hSquare).
have hm : t <= M.
  rewrite leNgt; apply/negP=> hLt.
  have ht' : 0 < t := le_lt_trans hM hLt.
  have hContra : M*t < t^+2 by rewrite expr2 ltr_pM2r.
  by move: (lt_le_trans hContra (le_trans hTLe hBound)); rewrite ltxx.
apply: le_trans hBLe (le_trans hBound _).
have hh : M*t <= M*M := ler_wpM2l hM hm.
by rewrite expr2.
Qed.
