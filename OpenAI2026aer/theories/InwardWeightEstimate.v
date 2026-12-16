(** OpenAI (2026), Lemma 8.1. Oscillation of the bulk weight on a cell. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import RealCurveDerivativeUP RealCurvePolynomialDerivatives
  CubicalRetractionIntegralWeight.
From OpenAI2026aer Require Import MeanCutoff InwardCutoffProfile InwardCalculus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardWeightEstimate.
Variable R : realType.


(** Source for [aer_inward_ratio_difference]: blueprint eq:in:bulksigned.
    Cancel a common positive scale. *)
Lemma aer_inward_ratio_difference (x y H l K : R) :
  0 < H -> `|x-y|* l <= H*K -> `|x/H-y/H|* l <= K.
Proof.
move=> hp small.
rewrite -mulrBl normrM normfV (gtr0_norm hp) mulrAC ler_pdivrMr //.
by rewrite [K*H]mulrC.
Qed.

(** Source for [aer_inward_power_difference]: blueprint eq:in:bulksigned.
    Normalise the two depths by twice the central depth and
    apply the Lipschitz bound on the unit interval. *)
Lemma aer_inward_power_difference (p : nat) (x y z l d : R) :
  0 < z -> 0 <= x <= 2*z -> 0 <= y <= 2*z -> 0 <= l ->
  `|x-y|* l <= 2*z*d ->
  `|x^+p-y^+p|* l <= (2*z)^+p*(p%:R*d).
Proof.
move=> zp /andP[xn xv] /andP[yn yv] ln small.
have vp := mulr_gt0 (ltr0n R 2) zp.
have ux : 0 <= x/(2*z) <= 1 by rewrite (divr_ge0 xn (ltW vp)) /= ler_pdivrMr // mul1r.
have uy : 0 <= y/(2*z) <= 1 by rewrite (divr_ge0 yn (ltW vp)) /= ler_pdivrMr // mul1r.
have diff := aer_inward_ratio_difference vp small.
have step := ler_wpM2r ln (unit_power_lipschitz p ux uy).
rewrite -mulrA in step.
have hi := le_trans step (ler_wpM2l (ler0n R p) diff).
have eqn : x^+p-y^+p = (2*z)^+p*((x/(2*z))^+p-(y/(2*z))^+p).
  by rewrite mulrBr -!exprMn [(2*z)*(_/_)]mulrC divfK ?gt_eqF //
    [(2*z)*(_/_)]mulrC divfK ?gt_eqF.
have up := exprn_ge0 p (ltW vp).
by rewrite eqn normrM (ger0_norm up) -mulrA; exact (ler_wpM2l up hi).
Qed.

Variables (f df : R -> R) (M : R).
Hypothesis profile : aer_inward_profile f df M.
Local Notation cut := (aer_inward_profile_cut profile).

(** Source for [aer_inward_profile_lipschitz]: blueprint eq:in:bulksigned.
    Integrate the uniform derivative bound on either orientation
    of the interval. *)
Lemma aer_inward_profile_lipschitz x y : `|f x-f y| <= M*`|x-y|.
Proof.
have step (a b : R) (ab : a <= b) : `|f b-f a| <= M*`|b-a|.
  have der t := real_curve_derivative_from_differential ((aer_mean_profile cut).2 t).
  have dn : 0 <= b-a by rewrite subr_ge0.
  rewrite (ger0_norm dn) ler_norml; apply/andP; split.
  - rewrite -mulNr; apply: (@aer_lower_slope R f a b (-M) ab)=> t _.
    exists (df t); split; first exact (der t).
    by move: (aer_inward_profile_bound profile t); rewrite ler_norml=> /andP[].
  apply: (@aer_upper_slope R f a b M ab)=> t _.
  exists (df t); split; first exact (der t).
  exact (le_trans (ler_norm _) (aer_inward_profile_bound profile t)).
case: (leP y x)=> xy; first exact (step _ _ xy).
by rewrite distrC [ `|x-y|]distrC; exact (step _ _ (ltW xy)).
Qed.

(** Source for [aer_inward_weight_difference]: blueprint eq:in:bulksigned.
    Use the narrow transition width for the cutoff and the
    central depth for the power of the radial weight. *)
Theorem aer_inward_weight_difference (p : nat) (x y z H l d : R) :
  0 < H <= z -> 0 <= x <= 2*z -> 0 <= y <= 2*z -> 0 <= l -> 0 <= d ->
  `|x-y|* l <= 2*H*d ->
  `|(1-f (x/H))*x^+p-(1-f (y/H))*y^+p|* l <=
    (2^+p*z^+p)*((p%:R+2*M)*d).
Proof.
move=> /andP[hp hz] xc yc ln dn small.
have zp := lt_le_trans hp hz.
have vp := mulr_gt0 (ltr0n R 2) zp.
have mn := le_trans ler01 (aer_inward_profile_constant profile).
have high := le_trans small (ler_wpM2r dn (ler_wpM2l (ler0n R 2) hz)).
have power := aer_inward_power_difference p zp xc yc ln high.
have aux : `|x-y|* l <= H*(2*d) by rewrite mulrCA mulrA.
have change0 := aer_inward_ratio_difference hp aux.
have prof : `|f (y/H)-f (x/H)|* l <= 2*M*d.
  rewrite distrC.
  apply: (le_trans (ler_wpM2r ln (aer_inward_profile_lipschitz _ _))).
  have same : 2*M*d = M*(2*d) by ring.
  by rewrite same -mulrA; exact (ler_wpM2l mn change0).
have [fx0 fx1] := andP (aer_mean_range cut (x/H)).
have a : `|1-f (x/H)| <= 1 by rewrite ger0_norm; lra.
have py := exprn_ge0 p (andP yc).1.
have pyv : y^+p <= (2*z)^+p := lerXn2r p (andP yc).1 (ltW vp) (andP yc).2.
have eqn : (1-f (x/H))*x^+p-(1-f (y/H))*y^+p =
    (1-f (x/H))*(x^+p-y^+p) + y^+p*(f (y/H)-f (x/H)) by ring.
rewrite eqn -exprMn [(_+_)*d]mulrDl mulrDr.
apply: (le_trans (ler_wpM2r ln (ler_normD _ _))).
rewrite mulrDl !normrM (ger0_norm py) -!mulrA.
apply: lerD.
- apply: (le_trans (ler_piMl (mulr_ge0 (normr_ge0 _) ln) a)).
  exact power.
have end0 := ler_pM py (mulr_ge0 (normr_ge0 _) ln) pyv prof.
by rewrite -!mulrA in end0.
Qed.
End InwardWeightEstimate.
