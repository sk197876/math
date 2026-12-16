(** MK2, Lemma 7.6. For the autonomous Dirichlet energy, the
    integral of the first differential gives its support and
    its derivative in each zero-trace direction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal ring lra.
From Federer Require Import Hom RealNormUP NormClassOneUP
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  NormHigherDifferentialUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic SummableIncreasingLimits.
From MK2 Require Import ConvexTaylorEnergy.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletEnergyEstimates.
Variables (R : realType) (H : lmodType R).
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).
Local Notation DN f j x z := (has_norm_higher_differential N ev ZN setT f j x z).
Variables (G : H -> R^o) (D : forall j, H -> Z j).
Hypotheses (hD : forall j x, DN G j x (D j x))
  (hDc : norm_class_zero N (ZN 2%N) setT (D 2%N)).
Variables (c C : R).
Hypothesis hDiag :
  forall x u, c*(N u)^+2 <= ev 2%N [ffun _ : 'I_2 => u] (D 2%N x)
    <= C*(N u)^+2.
Local Notation DG z := (continuous_multilinear_one_operator (hZ 1%N) (D 1%N z)).
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (U V : X -> H).

(** Source for [mk2_7_6_dirichlet_energy_increment]: the
    autonomous convex integral in the direct-method step of MK2 7.6.
    The energy at the perturbed field keeps the original measure. *)
Theorem mk2_7_6_dirichlet_energy_increment (t a b l q : R) :
  Int (fun x => G (U x)) a ->
  Int (fun x => G (U x+t*:V x)) b ->
  Int (fun x => DG (U x) (V x)) l ->
  Int (fun x => (N (V x))^+2) q ->
  (c*t^+2*q/2) <= (b-a-t * l) <= (C*t^+2*q/2).
Proof.
move=> ha hb hl hq.
have hPair := @real_total_integral_scale R X mu hm (fun x => DG (U x) (V x)) l t hl.
have hDifference := @real_total_integral_subtract R X mu hm _ _ _ _ hb ha.
have hRem := @real_total_integral_subtract R X mu hm _ _ _ _ hDifference hPair.
have hBound x :
    (c*t^+2/2)*(N (V x))^+2 <=
      G (U x+t*:V x)-G (U x)-t*DG (U x) (V x)
    <= (C*t^+2/2)*(N (V x))^+2.
  have h := @mk2_7_6_energy_tangent_bounds R H N hN G D c C hD hDc hDiag (U x) (t*:V x).
  have eN : (N (t*:V x))^+2 = t^+2*(N (V x))^+2.
    by rewrite (real_seminorm_scale hN.1) exprMn -normrX (ger0_norm (sqr_ge0 t)).
  have eDG : ev 1%N [ffun _ : 'I_1 => t*:V x] (D 1%N (U x)) = t*DG (U x) (V x).
    change (hom_as_linear (DG (U x)) (t*:V x) =
      t*:hom_as_linear (DG (U x)) (V x)).
    by rewrite linearZ.
  have eC d : d*(t^+2*(N (V x))^+2)/2 = (d*t^+2/2)*(N (V x))^+2 by ring.
  by rewrite eN eDG !eC in h.
have hLow := @real_total_integral_scale R X mu hm _ _ (c*t^+2/2) hq.
have hHigh := @real_total_integral_scale R X mu hm _ _ (C*t^+2/2) hq.
have hAE := @measure_almost_everywhere_true R X mu hm.
have hL := @summable_total_integral_le_almost R X mu hm _ _ _ _ hLow hRem.
have hR := @summable_total_integral_le_almost R X mu hm _ _ _ _ hRem hHigh.
have e d : d*t^+2/2*q = d*t^+2*q/2 by ring.
apply/andP; split.
- rewrite -e -lee_fin; apply: hL.
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hAE)=> x _.
  exact: (andP (hBound x)).1.
rewrite -e -lee_fin; apply: hR.
apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hAE)=> x _.
exact: (andP (hBound x)).2.
Qed.

(** Source for [mk2_7_6_stationary_from_dirichlet_minimum]: the
    weak equation at a Dirichlet minimizer in MK2 7.6.
    The admissible variations of a fixed gradient field are tested
    on the line in a single compactly supported direction. *)
Theorem mk2_7_6_stationary_from_dirichlet_minimum (a l q : R) :
  0 <= C -> 0 <= q ->
  Int (fun x => G (U x)) a ->
  Int (fun x => DG (U x) (V x)) l ->
  Int (fun x => (N (V x))^+2) q ->
  (forall t : R, exists b, a <= b /\ Int (fun x => G (U x+t*:V x)) b) ->
  l = 0.
Proof.
move=> hC hq0 ha hl hq hMin.
pose s := C*q+1.
have hs : 0 < s by rewrite /s addrC ltr_pwDl ?mulr_ge0.
pose t := -l/s.
have [b [hb hbi]] := hMin t.
have h := (andP (mk2_7_6_dirichlet_energy_increment ha hbi hl hq)).2.
have hb0 : 0 <= b-a by rewrite subr_ge0.
have hI : 0 <= t * l+C*t^+2*q/2 by lra.
have hs0 : s != 0 := lt0r_neq0 hs.
have hA : C*t^+2*q/2 <= s*t^+2/2.
  have hsC : C*q <= s by rewrite /s lerDl.
  have hScale := @ler_wpM2r R (t^+2/2) (divr_ge0 (sqr_ge0 _) (ler0n R 2)) _ _ hsC.
  have e1 : C*t^+2*q/2 = C*q*(t^+2/2) by ring.
  have e2 : s*t^+2/2 = s*(t^+2/2) by ring.
  by rewrite e1 e2.
have hT : t * l = -(s*t^+2).
  have hSt : s*t = -l by rewrite /t mulrC divfK.
  by rewrite expr2 mulrA hSt mulNr opprK mulrC.
have hB := le_trans hI (lerD (lexx (t * l)) hA).
rewrite hT in hB.
have hT0 : 0 <= s*t^+2 := mulr_ge0 (ltW hs) (sqr_ge0 _).
have htSquare : s*t^+2 = 0 by lra.
have ht : t = 0.
  apply/eqP; move/eqP: htSquare.
  by rewrite mulf_eq0 (negPf hs0) /= expf_eq0 /=.
have hSI : s^-1 != 0 by rewrite invr_eq0.
move/eqP: ht; rewrite /t mulf_eq0 (negPf hSI) orbF oppr_eq0.
by move=> /eqP.
Qed.
End DirichletEnergyEstimates.
