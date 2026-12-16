(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    Use the selected radii from Proposition 8.3. On those radii the
    base volume and the error in the projected mass are both smaller
    than the fraction required by the two height moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  FlatPolynomialPositiveDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import RadialKernel RadialDifferentiation RadialWeights HeightLower
  InwardBootstrap InwardDoubling InwardRadii HeightConcentration SelectedHeight.
From Federer Require Import RealPower.
From Federer Require Import FlatExponentialPowerBound MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialZeroExtension PartialExtendedOrderLoci MeasureRestriction
  MeasureIntegralComparison RestrictedIntegralIdentity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PositiveHeight.
Variable R : realType.
Local Notation L := (@RealExponential.logarithm R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

(** Source for [aer_relative_height_small]: blueprint in:finish,
    eq:in:influencemass. The lower bound for T gives a quadratic
    bound for the relative height H/r squared. *)
Lemma aer_relative_height_small (H : R -> R) (a C K e : R) :
  0 < K -> 0 < e -> (forall s, a <= s -> 0 < H s) ->
  (forall s, a <= s -> 2*s-C <= aer_inward_log H s) ->
  exists d, 0 < d /\ forall r, 0 < r <= d -> K * (H (-L r)/r^+2) <= e.
Proof.
move=> K0 e0 height size.
pose b := Num.max a ((C-L (e/K))/2).
exists (E (-b)); split; first exact: real_exponential_positive laws _.
move=> r /andP[r0 small]; rewrite (aer_inward_radius _ r0) in small.
rewrite /b ge_max in small; move: small=> /andP[as_ high].
have hs := height _ as_.
have bound := size _ as_.
rewrite (aer_inward_logE hs) opprK (real_exponential_logarithm laws r0)
  real_logarithm_ratio ?exprn_gt0 // in bound.
rewrite mulrC -ler_pdivlMr // -real_logarithm_order ?divr_gt0 ?exprn_gt0 //.
rewrite real_logarithm_ratio ?exprn_gt0 //; lra.
Qed.

Variable X : topologicalType.
Variable mu : set X -> \bar R.
Hypothesis is_mu : is_measure mu.
Variables (m p Q : nat) (t z h : X -> R) (I J : R -> R).
Variables (C c a l beta : R) (A N w v dH eta : R -> R).
Variable influence : set X.
Variable base : R -> \bar R.
Local Notation H := (aer_normalised_moment (m%:R:R) I).
Local Notation tube r := [set x | t x < (l*r)^+2].
Local Notation inner r f y :=
  (is_measure_integral (measure_restrict mu (tube r)) (real_total_integrand f) y%:E).

(** Source for [aer_positive_height_excluded]: blueprint in:finish,
    eq:in:heightlower to eq:in:influencemass. The higher moment and
    mass comparison are required only when both energies are bounded.
    Their constants may depend on the bound for those energies. *)
Theorem aer_positive_height_excluded :
  (2 <= p)%N -> 0 < l < 1 -> 2 < beta ->
  (forall x, h x <= 1) -> (forall x, 0 <= z x) ->
  (forall x, ~ influence x -> z x = 0) ->
  aer_radial_integrals mu p.-1 t (fun x => 2 * p%:R * (z x)^+2 * h x) I J ->
  aer_inward_estimates m%:R C c a A H N w v dH eta ->
  (forall e, 0 < e -> exists d, 0 < d /\ forall r, 0 < r <= d ->
    (base r <= (e*r^+m)%R%:E)%E) ->
  (forall M : R, exists K d, 0 < K /\ 0 < d /\ forall r, 0 < r <= d ->
    (w (-L r))^+2 <= M -> N (-L r) <= M ->
    measure_measurable mu (tube r) /\
    open [set x | (tube r) x /\ 0 < z x] /\
    exists B G, inner r (fun x => (z x)^+2) B /\
      inner r (fun x => pow (z x) beta) G /\
      G <= K * pow (H (-L r)) (beta/2) * r^+m /\
      (mu (tube r `&` influence) <= (Q%:R:R)%:E * base r +
       (K * (H (-L r)/r^+2)*r^+m)%R%:E)%E) ->
  False.
Proof.
move=> p2 l01 beta2 h1 z0 off moments inward small_base selected.
have l0 := (andP l01).1.
have [r0 [_ [r00 [_ [_ comparison]]]]] := aer_inward_doubling inward.
have [u [U [u0 [_ lower]]]] := comparison l l01.
have [r [M [_ [limit bounded]]]] := aer_selected_radii inward.
have [K [d [K0 [d0 estimates]]]] := selected M.
pose q := u * l^+m / (2 * p%:R).
have p0 : 0 < (p%:R:R) by rewrite ltr0n; exact: ltnW p2.
have q0 : 0 < q by rewrite /q divr_gt0 // !mulr_gt0 ?exprn_gt0.
have [e [e0 vanish]] := @aer_selected_height_vanishes R X mu is_mu beta q K Q beta2 q0 K0.
have [b [b0 volume]] := small_base e e0.
have [f [f0 error]] := @aer_relative_height_small H a C K e K0 e0
  (aer_inward_height inward) (aer_inward_log_lower inward).
have cutoff : 0 < Num.min r0 (Num.min d (Num.min b f)) by rewrite !lt_min r00 d0 b0 f0.
have [j tail] := limit _ cutoff.
have high := tail j (leqnn _).
rewrite !lt_min in high; move: high=> /andP[jr /andP[jd /andP[jb jf]]].
have [/andP[pos small] [radial normal]] := bounded j.
have test x (hx : r j < x) : 0 < r j <= x by rewrite pos ltW.
have [meas [opened [B [G [square [higher [upper mass]]]]]]] :=
  estimates _ (test _ jd) radial normal.
have lo := (andP (lower _ (test _ jr))).1.
have [_ second] := @aer_inner_height_lower R X mu is_mu m p t z h I J p2 h1 moments
  l (r j) u B l0 pos u0 meas square lo.
have low := volume _ (test _ jb).
have rr := exprn_gt0 m pos.
have defect := ler_wpM2r (ltW rr) (error _ (test _ jf)).
rewrite (aer_inward_radius _ pos) in small.
have height := aer_inward_height inward small.
have zero := vanish _ _ _ _ _ _ _ _ _ z0 opened (fun x _ => off x)
  (ltW height) rr square higher second upper mass low (ltac:(by rewrite lee_fin)).
by move: height; rewrite zero.1 ltxx.
Qed.
End PositiveHeight.
