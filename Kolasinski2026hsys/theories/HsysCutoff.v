(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 4.6 (lem:lower-mass): the function gamma : R -> R of class
    infinity with 0 <= gamma <= 1, gamma(tau) = 1 for tau <= t, gamma(tau)
    = 0 for tau >= t + 3(s - t)/4 and 0 <= -gamma' <= 2 (s - t)^(-1). It is
    obtained by rescaling gamma_0 = 1 - (int_0^tau phi) / (int_0^1 phi)
    for a smooth plateau phi built from the cutoff of Federer 3.1.11, p.
    223; class infinity is Federer 3.1.11, p. 220, in the form of a
    sequence of successive derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring lra.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormClassOneUP
  NormHigherCurveDerivativeUP RealCurveDerivativeUP PuncturedRealLinearLimits
  RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives LocalRealDerivativeAgreement
  ScalarSmoothSequenceUP ScalarSmoothSequenceArithmetic
  ScalarSmoothCompositionSealed ScalarUnitCutoffUP ScalarUnitCutoffSealed
  RealMetricBackground ExtendedRealOrderTopology PartialFunctionBasic
  MeasureUP MeasureSubsetIntegral LebesgueScalarMeasure EuclideanLebesgueBoxes
  BoundedScalarPrefixPrimitive ContinuousScalarPrefixDifferentiation
  RealSegmentIntegralDifference FiniteSubsetRealConstantBounds
  ScalarClassZeroMeasurable RealOpenIntervals ContinuousMultilinearUP
  NormClassHigherUP ScalarUnitCutoffSmooth.
From Kolasinski2026 Require Import HsysOdeTools.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SmoothTools.
Variable R : realType.

(** Source for [hsys_smooth_sequenceP]: Federer 3.1.11, p. 220: a
    sequence of successive derivatives in the sense of 2.9.19 is a smooth
    derivative sequence ([is_scalar_smooth_derivative_sequence]).
    Supporting lemma for 4.6. *)
Lemma hsys_smooth_sequenceP (f : R -> R) (F : nat -> R -> R) :
  (forall x, F 0%N x = f x) ->
  (forall k a, has_real_curve_derivative (F k) a (F k.+1 a)) ->
  is_scalar_smooth_derivative_sequence f F.
Proof.
move=> h0 hF; split=> // k a; exact: real_curve_derivative_full_differential.
Qed.

(** Source for [hsys_smooth_sequence_derivative]: Federer 3.1.11, p. 220:
    the members of a smooth derivative sequence are successive
    derivatives. Supporting lemma for 4.6. *)
Lemma hsys_smooth_sequence_derivative (f : R -> R) (F : nat -> R -> R) k a :
  is_scalar_smooth_derivative_sequence f F ->
  has_real_curve_derivative (F k) a (F k.+1 a).
Proof. by move=> [_ hF]; exact: real_curve_derivative_from_differential. Qed.

(** Source for [hsys_constant_derivative]: Federer 2.9.19, p. 163: a
    constant function has derivative 0. Supporting lemma for 4.6. *)
Lemma hsys_constant_derivative (c x : R) :
  has_real_curve_derivative (fun _ : R => c) x 0.
Proof.
apply: punctured_real_limit_congr (punctured_real_constant_limit 0) => h _.
by rewrite subrr mul0r.
Qed.

(** Source for [hsys_affine_derivative]: Federer 2.9.19, p. 163: the
    derivative of y |-> al y + be is al. Supporting lemma for 4.6. *)
Lemma hsys_affine_derivative (al be x : R) :
  has_real_curve_derivative (fun y => al * y + be) x al.
Proof.
apply: punctured_real_limit_congr (punctured_real_constant_limit al) => h hh.
have -> : al * (x + h) + be - (al * x + be) = al * h by ring.
by rewrite mulfK.
Qed.

(** Source for [hsys_smooth_sequence_affine]: Federer 3.1.11, p. 220: an
    affine function is of class infinity. Supporting lemma for 4.6. *)
Lemma hsys_smooth_sequence_affine (al be : R) :
  is_scalar_smooth_derivative_sequence (fun y => al * y + be)
    (fun k y => match k with 0%N => al * y + be | 1%N => al | _ => 0 end).
Proof.
apply: hsys_smooth_sequenceP => // -[|[|k]] a /=.
- exact: hsys_affine_derivative.
- exact: hsys_constant_derivative.
- exact: hsys_constant_derivative.
Qed.

(** Source for [hsys_smooth_sequence_sub]: Federer 3.1.11, p. 220: the
    difference of two functions of class infinity is of class infinity.
    Supporting lemma for 4.6. *)
Lemma hsys_smooth_sequence_sub (f g : R -> R) (F G : nat -> R -> R) :
  is_scalar_smooth_derivative_sequence f F ->
  is_scalar_smooth_derivative_sequence g G ->
  is_scalar_smooth_derivative_sequence (fun x => f x - g x)
    (fun k x => F k x - G k x).
Proof.
move=> hf hg; apply: hsys_smooth_sequenceP.
  by move=> x; rewrite hf.1 hg.1.
move=> k a; apply: has_real_curve_derivative_subtract.
  exact: hsys_smooth_sequence_derivative hf.
exact: hsys_smooth_sequence_derivative hg.
Qed.

(** Source for [hsys_derivative_class_zero]: Federer 3.1.11, p. 220: a
    function with a derivative at every point is of class 0. Supporting
    lemma for 4.6. *)
Lemma hsys_derivative_class_zero (f : R -> R) :
  (forall a, exists v, has_real_curve_derivative f a v) ->
  norm_class_zero (fun t : R^o => `|t|) (fun t : R^o => `|t|)
    (fun _ => True) f.
Proof.
move=> hf a _; split; first by exists 1; split.
move=> e he; have [v hv] := hf a.
have [d [hd hc]] := hsys_derivative_continuous hv he.
exists d; split=> // h _ hhd.
have [->|hh] := eqVneq h 0; first by rewrite addr0 subrr normr0.
by apply: hc; rewrite normr_gt0 hh hhd.
Qed.

End SmoothTools.

Section Plateau.
Variable R : realType.
Local Notation eta := (@ScalarUnitCutoff.value R).

(** Source for [hsys_plateau]: proof of 4.6, construction of gamma: the
    plateau phi(x) = eta(12 x - 10) - eta(12 x - 1) for the cutoff eta of
    Federer 3.1.11, p. 223. *)
Definition hsys_plateau (x : R) := eta (12 * x - 10) - eta (12 * x - 1).

(** Source for [hsys_plateau_smooth]: proof of 4.6: phi is of class
    infinity, by Federer 3.1.11, pp. 220, 223. *)
Lemma hsys_plateau_smooth :
  exists P, is_scalar_smooth_derivative_sequence hsys_plateau P.
Proof.
have [H hH] := ScalarUnitCutoff.smooth_derivatives R.
have [P1 hP1] := ScalarSmoothComposition.derivatives hH
  (hsys_smooth_sequence_affine (12 : R) (- 10)).
have [P2 hP2] := ScalarSmoothComposition.derivatives hH
  (hsys_smooth_sequence_affine (12 : R) (- 1)).
by eexists; exact: hsys_smooth_sequence_sub hP1 hP2.
Qed.

(** Source for [hsys_plateau_bounds]: proof of 4.6: 0 <= phi <= 1. *)
Lemma hsys_plateau_bounds x : 0 <= hsys_plateau x <= 1.
Proof.
have he := ScalarUnitCutoff.laws R; rewrite /hsys_plateau.
have h1 := scalar_unit_cutoff_bounds he (12 * x - 10).
have h2 := scalar_unit_cutoff_bounds he (12 * x - 1).
have h3 : eta (12 * x - 1) <= eta (12 * x - 10).
  by apply: (scalar_unit_cutoff_nonincreasing he); lra.
move: h1 h2 => /andP[h1a h1b] /andP[h2a h2b].
by apply/andP; split; lra.
Qed.

(** Source for [hsys_plateau_left]: proof of 4.6: phi(x) = 0 for x <=
    1/12. *)
Lemma hsys_plateau_left x : x <= 12^-1 -> hsys_plateau x = 0.
Proof.
move=> hx; have he := ScalarUnitCutoff.laws R; rewrite /hsys_plateau.
by rewrite !(scalar_unit_cutoff_lower he) ?subrr //; lra.
Qed.

(** Source for [hsys_plateau_right]: proof of 4.6: phi(x) = 0 for x >=
    11/12. *)
Lemma hsys_plateau_right x : 11 / 12 <= x -> hsys_plateau x = 0.
Proof.
move=> hx; have he := ScalarUnitCutoff.laws R; rewrite /hsys_plateau.
by rewrite !(scalar_unit_cutoff_upper he) ?subrr //; lra.
Qed.

(** Source for [hsys_plateau_one]: proof of 4.6: phi(x) = 1 for 1/6 <= x
    <= 5/6. *)
Lemma hsys_plateau_one x : 6^-1 <= x -> x <= 5 / 6 -> hsys_plateau x = 1.
Proof.
move=> hx1 hx2; have he := ScalarUnitCutoff.laws R; rewrite /hsys_plateau.
rewrite (scalar_unit_cutoff_lower he) ?(scalar_unit_cutoff_upper he) ?subr0 //;
  lra.
Qed.

End Plateau.

Section UnitCutoff.
Variable R : realType.
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation phi := (@hsys_plateau R).

(** Source for [hsys_primitive_increment]: proof of 4.6: if g(t) is the
    integral of psi over [0, t] for 0 <= t <= 1 and c <= psi <= C on [u,
    v], then c (v - u) <= g(v) - g(u) <= C (v - u); Federer 2.4.10, p.
    85, and 2.5.17, p. 111. Supporting lemma. *)
Lemma hsys_primitive_increment (psi g : R -> R) (u v c C : R) :
  (forall t, 0 <= t <= 1 -> is_measure_subset_integral L `[0, t]
    (partial_function_total
      (fun t : real_line_metric R => ((psi t)%:E : extended_real_line R)))
    (g t)%:E) ->
  0 <= u -> u <= v -> v <= 1 ->
  (forall x, u <= x -> x <= v -> c <= psi x <= C) ->
  c * (v - u) <= g v - g u <= C * (v - u).
Proof.
move=> hg hu huv hv hb.
have hu1 : 0 <= u <= 1 by rewrite hu (le_trans huv hv).
have hv1 : 0 <= v <= 1 by rewrite (le_trans hu huv) hv.
have hd :=
  lebesgue_segment_integral_finite_difference hu huv (hg u hu1) (hg v hv1).
apply: (finite_subset_real_constant_bounds (lebesgue_scalar_is_measure R)
  (lebesgue_scalar_segment_measurable u v) (lebesgue_scalar_segment huv) _ hd).
by move=> x; rewrite /= in_itv /= => /andP[hx1 hx2]; exact: hb.
Qed.

(** Source for [hsys_unit_cutoff_slope]: proof of 4.6, gamma on the unit
    scale: gamma_0 = 1 - (int_0^tau phi) / (int_0^1 phi) is of class
    infinity, 0 <= gamma_0 <= 1, gamma_0 = 1 on (-infinity, 0], gamma_0 = 0
    on [1, infinity), and 0 <= -gamma_0' <= 3/2 because int_0^1 phi >=
    2/3. The derivative of the primitive is phi by Federer 3.2.33, p. 270
    ([continuous_scalar_prefix_derivative]). *)
Theorem hsys_unit_cutoff_slope : exists (g0 dg0 : R -> R) (G0 : nat -> R -> R),
  [/\ is_scalar_smooth_derivative_sequence g0 G0,
    forall x, has_real_curve_derivative g0 x (dg0 x),
    forall x, 0 <= g0 x <= 1,
    (forall x, x <= 0 -> g0 x = 1) /\ (forall x, 1 <= x -> g0 x = 0) &
    forall x, 0 <= - dg0 x <= 3 / 2].
Proof.
have [P hP] := hsys_plateau_smooth R.
have hP0 : P 0%N = phi by apply: funext => x; rewrite hP.1.
have hPd x : has_real_curve_derivative phi x (P 1%N x).
  by rewrite -hP0; exact: hsys_smooth_sequence_derivative hP.
have hc0 := hsys_derivative_class_zero (fun a => ex_intro _ _ (hPd a)).
have [g hg] := bounded_scalar_prefix_primitive_exists
  (scalar_class_zero_extended_measurable hc0) (@hsys_plateau_bounds R).
have hinc := hsys_primitive_increment hg.
have hFTC x : 0 < x -> x < 1 -> has_real_curve_derivative g x (phi x).
  by move=> hx0 hx1; exact: continuous_scalar_prefix_derivative hc0 hg _.
pose cl (x : R) := Num.min (Num.max x 0) 1.
have hcl0 x : x <= 0 -> cl x = 0.
  by move=> hx; rewrite /cl (max_r hx) (min_l ler01).
have hcl1 x : 0 <= x -> x <= 1 -> cl x = x.
  by move=> hx0 hx1; rewrite /cl (max_l hx0) (min_l hx1).
have hcl2 x : 1 <= x -> cl x = 1.
  move=> hx; rewrite /cl (max_l (le_trans ler01 hx)); exact: min_r.
have hcl x : 0 <= cl x <= 1.
  case: (leP x 0) => [/hcl0 ->|hx0]; first by rewrite lexx ler01.
  case: (leP x 1) => [hx1|/ltW /hcl2 ->]; last by rewrite ler01 lexx.
  by have hx0' := ltW hx0; rewrite hcl1 // hx0' hx1.
pose m := g 1 - g 0.
pose G x := g (cl x) - g 0.
have hzero u v : 0 <= u -> u <= v -> v <= 1 ->
    (forall y, u <= y -> y <= v -> phi y = 0) -> g v = g u.
  move=> hu huv hv h0.
  have hb y : u <= y -> y <= v -> 0 <= phi y <= 0.
    by move=> hy1 hy2; rewrite h0 // lexx.
  have := hinc u v 0 0 hu huv hv hb; rewrite !mul0r => /andP[h1 h2].
  by apply/eqP; rewrite -subr_eq0 eq_le h2 h1.
have hGl x : x <= 12^-1 -> G x = 0.
  move=> hx; case: (leP x 0) => hx0; first by rewrite /G hcl0 // subrr.
  rewrite /G hcl1 ?ltW //; last by lra.
  rewrite (hzero 0 x) ?subrr ?lexx ?ltW //; first by lra.
  by move=> y _ hy; apply: hsys_plateau_left; lra.
have hGr x : 11 / 12 <= x -> G x = m.
  move=> hx; case: (leP 1 x) => hx1; first by rewrite /G hcl2.
  rewrite /G hcl1 ?ltW //; last by lra.
  rewrite /m (hzero x 1) ?lexx ?ltW //; first by lra.
  by move=> y hy _; apply: hsys_plateau_right; lra.
have hGb x : 0 <= G x <= m.
  have /andP[hc1 hc2] := hcl x.
  have hb y : 0 <= phi y <= 1 := hsys_plateau_bounds y.
  have h1 := hinc 0 (cl x) 0 1 (lexx 0) hc1 hc2 (fun y _ _ => hb y).
  have h2 := hinc (cl x) 1 0 1 hc1 hc2 (lexx 1) (fun y _ _ => hb y).
  move: h1 h2; rewrite /G /m !mul0r => /andP[h1 _] /andP[h2 _].
  by apply/andP; split; lra.
have hm : 2 / 3 <= m.
  have hb y : 0 <= phi y <= 1 := hsys_plateau_bounds y.
  have h6 : (0 : R) <= 6^-1 by lra.
  have h61 : (6^-1 : R) <= 5 / 6 by lra.
  have h56 : (5 / 6 : R) <= 1 by lra.
  have hone y : 6^-1 <= y -> y <= 5 / 6 -> 1 <= phi y <= 1.
    by move=> hy1 hy2; rewrite hsys_plateau_one // lexx.
  have h1 := hinc 0 6^-1 0 1 (lexx 0) h6 (le_trans h61 h56) (fun y _ _ => hb y).
  have h2 := hinc 6^-1 (5 / 6) 1 1 h6 h61 h56 hone.
  have h3 := hinc (5 / 6) 1 0 1 (le_trans h6 h61) h56 (lexx 1)
    (fun y _ _ => hb y).
  move: h1 h2 h3; rewrite /m => /andP[h1 _] /andP[h2 _] /andP[h3 _].
  by lra.
have hGd x : has_real_curve_derivative G x (phi x).
  case: (ltP x 12^-1) => hxl.
    rewrite hsys_plateau_left ?ltW //.
    apply: (@real_derivative_neighbourhood_agreement _ (fun _ => 0) G x
      (12^-1 - x)); first by rewrite subr_gt0.
      move=> y; rewrite ltr_norml => /andP[_ hy].
      by rewrite hGl //; lra.
    exact: hsys_constant_derivative.
  case: (ltP (11 / 12) x) => hxr.
    rewrite hsys_plateau_right ?ltW //.
    apply: (@real_derivative_neighbourhood_agreement _ (fun _ => m) G x
      (x - 11 / 12)); first by rewrite subr_gt0.
      move=> y; rewrite ltr_norml => /andP[hy _].
      by rewrite hGr //; lra.
    exact: hsys_constant_derivative.
  have hx0 : 0 < x by lra.
  have hx1 : x < 1 by lra.
  have hd : has_real_curve_derivative (fun y => g y - g 0) x (phi x - 0).
    exact: has_real_curve_derivative_subtract (hFTC x hx0 hx1)
      (hsys_constant_derivative _ _).
  rewrite subr0 in hd.
  have hag y : 0 <= y -> y <= 1 -> g y - g 0 = G y.
    by move=> hy0 hy1; rewrite /G hcl1.
  exact: (@real_derivative_segment_interior_agreement _ (fun y => g y - g 0)
    G 0 1 x (phi x) hag hx0 hx1).1 hd.
have hm0 : 0 < m by lra.
pose g0 x := 1 - m^-1 * G x.
pose dg0 x := - m^-1 * phi x.
have hg0d x : has_real_curve_derivative g0 x (dg0 x).
  have h := has_real_curve_derivative_subtract (hsys_constant_derivative 1 x)
    (real_curve_derivative_scale (m^-1) (hGd x)).
  by rewrite sub0r -mulNr in h.
pose G0 k := if k is k'.+1 then (fun x => - m^-1 * P k' x) else g0.
exists g0, dg0, G0; split=> //.
- apply: hsys_smooth_sequenceP => // -[|k] a /=.
    by rewrite hP.1; exact: hg0d.
  exact: real_curve_derivative_scale (hsys_smooth_sequence_derivative _ _ hP).
- move=> x; have /andP[h1 h2] := hGb x; rewrite /g0.
  have hq : 0 <= m^-1 * G x <= 1.
    apply/andP; split; first by rewrite mulr_ge0 // invr_ge0 ltW.
    by rewrite mulrC ler_pdivrMr // mul1r.
  by move: hq => /andP[hq1 hq2]; apply/andP; split; lra.
- split=> x hx; rewrite /g0.
    by rewrite hGl ?mulr0 ?subr0 //; lra.
  rewrite hGr; last by lra.
  by rewrite mulVf ?subrr // gt_eqF.
- move=> x; rewrite /dg0 mulNr opprK.
  have /andP[hp1 hp2] := hsys_plateau_bounds x.
  have hm1 : 0 <= m^-1 by rewrite invr_ge0 ltW.
  apply/andP; split; first exact: mulr_ge0.
  apply: le_trans (ler_wpM2l hm1 hp2) _.
  rewrite mulr1 -(invrK (3 / 2)) lef_pV2 ?posrE ?invr_gt0 //; last by lra.
  by rewrite invf_div.
Qed.

End UnitCutoff.

Section Cutoff.
Variable R : realType.

(** Source for [hsys_cutoff]: Kolasiński (2026), proof of 4.6: for t < s
    there is gamma : R -> R of class infinity (Federer 3.1.11, p. 220) with
    0 <= gamma <= 1, gamma(tau) = 1 for tau <= t, gamma(tau) = 0 for tau
    >= t + 3(s - t)/4, and 0 <= -gamma' <= 2 (s - t)^(-1); gamma(tau) =
    gamma_0((tau - t) / l) with l = 3 (s - t)/4. *)
Theorem hsys_cutoff (t s : R) : t < s ->
  exists (gamma dgamma : R -> R) (Gamma : nat -> R -> R),
  [/\ is_scalar_smooth_derivative_sequence gamma Gamma,
    forall x, has_real_curve_derivative gamma x (dgamma x),
    forall x, 0 <= gamma x <= 1,
    (forall x, x <= t -> gamma x = 1) /\
      (forall x, t + 3 * (s - t) / 4 <= x -> gamma x = 0) &
    forall x, 0 <= - dgamma x <= 2 * (s - t)^-1].
Proof.
move=> hts.
have [g0 [dg0 [G0 [hG0 hd0 hb0 [hl0 hr0] hs0]]]] := hsys_unit_cutoff_slope R.
pose l := 3 * (s - t) / 4.
have hl : 0 < l by rewrite /l divr_gt0 // mulr_gt0 // subr_gt0.
pose A x := l^-1 * x + - (l^-1 * t).
have hA x : A x = (x - t) / l by rewrite /A [RHS]mulrC mulrBr.
have [Gamma hGamma] := ScalarSmoothComposition.derivatives hG0
  (hsys_smooth_sequence_affine l^-1 (- (l^-1 * t))).
exists (fun x => g0 (A x)), (fun x => l^-1 * dg0 (A x)), Gamma; split=> //.
- move=> x; exact: real_curve_derivative_compose (hsys_affine_derivative _ _ _)
    (hd0 (A x)).
- split=> x hx; [apply: hl0 | apply: hr0]; rewrite hA.
    by rewrite pmulr_lle0 ?invr_gt0 // subr_le0.
  by rewrite ler_pdivlMr // mul1r lerBrDl.
- move=> x; have /andP[h1 h2] := hs0 (A x).
  rewrite -mulrN; apply/andP; split; first by rewrite mulr_ge0 // invr_ge0 ltW.
  apply: le_trans (ler_wpM2l _ h2) _; first by rewrite invr_ge0 ltW.
  have hst : s - t != 0 by rewrite gt_eqF // subr_gt0.
  suff -> : l^-1 * (3 / 2) = 2 * (s - t)^-1 by [].
  by rewrite /l; field.
Qed.

End Cutoff.

Section CutoffClassInfinity.
Variable R : realType.
Variable Z : nat -> lmodType R.
Variable evaluation : forall k, {ffun 'I_k -> R^o} -> Hom (Z k) R^o.
Variable ZN : forall k, Z k -> R.
Hypothesis hZ : forall k, is_continuous_multilinear_space
  (fun t : R^o => `|t|) (fun t : R^o => `|t|) (@evaluation k) (@ZN k).

(** Source for [hsys_cutoff_class_infinity]: Kolasiński (2026), proof of
    4.6, the function gamma of [hsys_cutoff] with class infinity in the
    sense of Federer 3.1.11, p. 220 ([norm_class_infinity]). *)
Theorem hsys_cutoff_class_infinity (t s : R) : t < s ->
  exists gamma dgamma : R -> R,
  [/\ norm_class_infinity (fun t : R^o => `|t|) (fun t : R^o => `|t|)
      evaluation ZN (fun _ => True) gamma,
    forall x, has_real_curve_derivative gamma x (dgamma x),
    forall x, 0 <= gamma x <= 1,
    (forall x, x <= t -> gamma x = 1) /\
      (forall x, t + 3 * (s - t) / 4 <= x -> gamma x = 0) &
    forall x, 0 <= - dgamma x <= 2 * (s - t)^-1].
Proof.
move=> hts; have [g [dg [G [hG hd hb hlr hs]]]] := hsys_cutoff hts.
exists g, dg; split=> //.
exact: (@scalar_smooth_sequence_class_infinity R Z evaluation ZN hZ g G hG).
Qed.

End CutoffClassInfinity.
