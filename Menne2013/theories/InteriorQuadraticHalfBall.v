(** Menne (2013), first reduction in Theorem 3.4, p. 723.
    Exhaust the half-ball by the half-balls of strict inner
    approximations to the original ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanRankOneInner EuclideanHomInnerCharts FiniteCoordinates HomCompositionDeterminant Hom
  InnerNorm InnerNormInequalities InnerMetric RealNormUP NormMetric HilbertFormCompactness
  FiniteNormMetricPolish RealMetricBackground BorelFunctionUP SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms CurrentMapDifferential EllipticL2 EllipticInwardBalls
  EuclideanBallVolume InnerNormedTopology CoveringFamilyUP PartialNormPower RealPower RecurrentContraction
  MeasureLpNorm SeparableTargetNormedMeasurability MeasurableNormedFunctionUP
  TotalScalarLpFiniteSeminorm FiniteLpLowerLimitFiniteness RestrictedFunctionMeasurability TotalScalarLpNormLaws
  MeasureLpNormUP InnerProductUP Bilinear RealPowerContinuity MeasureIntegralUniqueness
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence LatticeL1ApproximationLaws
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction MeasurableFunctionUP MeasurableTotalBasic
  PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpClosure.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation PotentialMorreyMollification.
From Giusti2003 Require Import DirichletEuclideanMeasurability BoundaryTraceDifferenceMoment
  BoundaryMeasurableScalarProduct BoundaryActualTraceErrors BoundaryWeakDerivativeRestriction
  BoundaryDivergenceEquationRestriction.
From Menne2013 Require Import NearIdentityLoadNorm InteriorApproximationCorrection.
From Menne2013 Require Import InteriorLoneDifference InteriorValueLoneBound InteriorLoneRestriction
  InteriorLpAbsorption DirichletGradientCoordinateMoments.
From Menne2013 Require Import InteriorVectorApproximation InteriorCorrectedApproximant
  InteriorQuadraticEstimate InteriorLpExhaustion.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorQuadraticHalfBall.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hU a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation M W E f := (is_measure_measurable_function (mu W) (partial_function_total (f : T -> E))).
Local Notation I W F b := (is_measure_integral (mu W) (real_total_integrand F) b%:E).
Local Notation SqY f := (fun x : T => (NY (f x))^+2).
Local Notation SqH f := (fun x : T => (NH (f x))^+2).
Local Notation Len f := (fun x : T => NH (f x)).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation L2 W := (total_scalar_lp (mu W) (2:R)%:E).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2).
Local Notation d W phi := (@current_map_differential R m k W phi).
Local Notation WE W coeff F phi := (fun x => elliptic_form_value (coeff x) (F x) (d W phi x)).
Variable p : R.
Hypotheses (hp : 2 <= p) (hmP : m%:R < p).

Local Notation Nh W := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation power := (-m%:R-1+m%:R/p).
Local Notation Val f := (fun x : T => NY (f x)).

Local Lemma negative_power_upper_near (r t e : R) :
  0 < r -> 0 < t -> 0 < e -> exists delta, 0 < delta /\
  forall s, 0 < s -> `|s-r| < delta -> real_power s (-t) <= real_power r (-t)+e.
Proof.
move=> hr ht he.
pose v := real_power r t.
have hv : 0 < v := real_power_strictly_positive _ hr.
pose z := (v^-1+e)^-1.
have hVe : 0 < v^-1+e by rewrite addr_gt0 ?invr_gt0.
have hz : 0 < z by rewrite /z invr_gt0.
have hVinv : 0 < v^-1 by rewrite invr_gt0.
have hzv : z < v.
  by rewrite /z -[v in _ < v]invrK ltf_pV2 ?posrE // ltrDl.
have hPos : 0 < v-z by rewrite subr_gt0.
have [delta hd hBound] := @real_power_local_bound R r t (v-z) (ltW hr) ht hPos.
exists delta; split; first exact hd.
move=> s hs hsr.
have hs0 : `|r-s| < delta by rewrite -opprB normrN.
have h := hBound s (ltW hs) hs0.
have hzB : z < real_power s t.
  move: h; rewrite -/v ltr_norml=> /andP[_ h].
  lra.
rewrite !real_power_negative_exponent //.
have hOrd : (real_power s t)^-1 < z^-1.
  by rewrite ltf_pV2 ?posrE ?real_power_strictly_positive.
by move: (ltW hOrd); rewrite /z invrK.
Qed.

Theorem menne_3_4_homogeneous_quadratic_half_ball_estimate :
  exists (A0 : A) (eps Gamma : R),
    (forall v w, elliptic_form_value A0 v w=dot v w) /\ 0 < eps /\ 0 < Gamma /\
  forall (a : T) r (coeff : X -> A) (u : X -> Y) (F : X -> H) j,
    0 < r ->
    (forall x, B a r x -> (op (A0-coeff x)%R <= eps%:E)%E) ->
    (forall v w, is_borel_function (fun x : T => (elliptic_form_value (coeff x) v w : RT))) ->
    (forall l, L2 (B a r) (fun x => u x l)) ->
    (forall i l, L2 (B a r) (fun x => F x (ex i) l) /\
      has_weak_derivative (hU a r) (gt_one_coordinate_multiindex i) (fun x => u x l) (fun x => F x (ex i) l)) ->
    I (B a r) (Val u) j ->
    (forall phi, is_elliptic_system_test (B a r) phi -> I (B a r) (WE (B a r) coeff F phi) 0) ->
    L (B a (r/2)) p (Len F) /\ Nh (B a (r/2)) (Len F) <= Gamma*real_power r power*j.
Proof.
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have hp0 : 0 < p := lt_le_trans ltr01 hp1.
have hMp : (m%:R/p < 1 :> R) by rewrite ltr_pdivrMr ?mul1r.
have hm0 : (0:R) <= m%:R := ler0n R m.
have hPower : 0 < -power by lra.
have [A0 [eps [Gamma [hRef [he [hGamma hInterior]]]]]] := @menne_3_4_quadratic_estimate_strict_inner_ball R n k p hp hmP.
exists A0,eps,Gamma; split; first exact hRef.
split; first exact he.
split; first exact hGamma.
move=> a r coeff u F j hr hClose hBorel hu hWeak hj hEq.
have hj0 : 0 <= j.
  have h := @total_integral_nonnegative R T (mu (B a r)) _ _ (hm (B a r))
    (fun x => inner_norm_nonnegative hY (u x)) hj.
  by move: h; rewrite lee_fin.
have hr2 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have [d [hd [_ hSmall]]] := @elliptic_positive_radii_decrease R (r/2) hr2.
pose s i := r-d i.
have hs0 i : 0 < s i by have [hd0 hd1] := andP (hd i); rewrite /s; lra.
have hs1 i : s i < r by have [hd0 _] := andP (hd i); rewrite /s; lra.
have hHalf (t : R) : 0 < t -> t/2 <= t by move=> ht; rewrite ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl ltW.
have hSub t q : t <= q -> B a t `<=` B a q by move=> h x hx; exact: lt_le_trans hx h.
have hFmeas t : t <= r -> M (B a t) HT F.
  move=> ht.
  apply: (@giusti_10_61_euclidean_gradient_measurable R T m k (mu (B a t)) (hm (B a t)) F).
  move=> [i l]; exact: (@gt_ball_lp_restriction R m a 2 t r _ (ler1n R 2) ht (hWeak i l).1).1.2.1.
have hEach t : 0 < t -> t < r ->
    L (B a (t/2)) p (Len F) /\ Nh (B a (t/2)) (Len F) <= Gamma*real_power t power*j.
  move=> ht htR.
  pose A := B a t.
  pose U := B a r.
  have hAU := hSub t r (ltW htR).
  have hAM := @gt_ball_lebesgue_measurable R m a t.
  have hUM : M A YT u.
    apply: (@giusti_10_61_euclidean_value_measurable R T k (mu A) (hm A) u).
    by move=> l; exact: (@gt_ball_lp_restriction R m a 2 t r _ (ler1n R 2) (ltW htR) (hu l)).1.2.1.
  have [j0 [hJ /andP[hJ0 hJB]]] := @menne_3_4_nonnegative_moment_restrict R T Leb hLeb U A (Val u) j
    hAU hAM (fun _ => inner_norm_nonnegative hY _) hj.
  have hF0 := hFmeas (t/2) (le_trans (hHalf t ht) (ltW htR)).
  have hEq0 theta : is_elliptic_system_test U theta -> exists l,
      I U (WE U coeff F theta) l /\
      I U (WE U (fun _ => A0) (fun _ => 0) theta) l.
    move=> htheta; exists 0; split; first exact: hEq.
    apply: (measure_integral_graph_equivalent _ (@real_total_zero_integral R T (mu U) (hm U)))=> x z.
    by rewrite !real_total_integrand_graph hRef (bil0l (inner_bilinear hH)).
  have hEqA theta : is_elliptic_system_test A theta -> I A (WE A coeff F theta) 0.
    move=> htheta.
    have [l [hl hL]] := @giusti_10_57_weak_divergence_equation_restrict R m k U A (hU a r)
      hAU hAM coeff (fun _ => A0) F (fun _ => 0) hEq0 theta htheta.
    have hZ : I A (WE A (fun _ => A0) (fun _ => 0) theta) 0.
      apply: (measure_integral_graph_equivalent _ (@real_total_zero_integral R T (mu A) (hm A)))=> x z.
      by rewrite !real_total_integrand_graph hRef (bil0l (inner_bilinear hH)).
    by have e := EFin_inj (measure_integral_unique hL hZ); rewrite -e.
  have [hL hBnd] := hInterior a t r coeff u F j0 ht htR
    (fun x hx => hClose x (hAU x hx)) hBorel hu hWeak hUM hJ hF0 hEqA.
  split; first exact hL.
  exact: le_trans hBnd (ler_wpM2l (mulr_ge0 (ltW hGamma) (real_power_nonnegative _ _)) hJB).
pose W := B a (r/2).
pose S i := B a (s i/2).
have hInvTwo : (0:R) <= (2:R)^-1 by rewrite invr_ge0 ler0n.
have hSW i : S i `<=` W := hSub _ _ (ler_wpM2r hInvTwo (ltW (hs1 i))).
have hSM i := @measure_restrict_measurable R T Leb W (S i) (@gt_ball_lebesgue_measurable R m a (s i/2)).
have hR i : measure_restrict (mu W) (S i)=mu (S i).
  apply: funext=> E; rewrite /measure_restrict; congr (Leb _).
  by apply/seteqP; split=> x; [move=> []|move=> [hx hE]; split; [exact: hSW i x hx|split]].
have hCov : measure_almost_everywhere (mu W) [set x : T | exists K, forall i, (K <= i)%N -> S i x].
  apply: (@measure_almost_everywhere_mono R T (mu W) (hm W) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb W))=> x hx.
  have hg : 0 < r-2*NX (x-a).
    have h := hx; change (is_true (NX (x-a) < r/2)) in h.
    lra.
  have [K hK] := hSmall _ hg.
  exists K=> i hi.
  have hx0 := hK i hi.
  change (NX (x-a) < s i/2).
  by rewrite /s; lra.
have hFinal : M W HT F := hFmeas (r/2) (hHalf r hr).
have hFinalM := @menne_3_4_gradient_length_measurable R m k a (r/2) F hFinal.
apply: (@menne_3_4_lp_exhaustion R T (mu W) (hm W) p S (Len F)
  (Gamma*real_power r power*j) hp1 hSM hFinalM hCov).
- move=> i; rewrite hR; exact: (hEach _ (hs0 i) (hs1 i)).1.
move=> e he0.
have hJ : 0 <= Gamma*j := mulr_ge0 (ltW hGamma) hj0.
have eBound t : Gamma*real_power t power*j=(Gamma*j)*real_power t power by ring.
case: (eqVneq (Gamma*j) 0)=> hJ0.
- exists 0%N=> i _; rewrite hR; apply: le_trans (hEach _ (hs0 i) (hs1 i)).2 _.
  by rewrite !eBound hJ0 !mul0r add0r (ltW he0).
have hJpos : 0 < Gamma*j by rewrite lt_neqAle eq_sym hJ0 hJ.
have [delta [hdelta hPowerBound]] := @negative_power_upper_near r (-power) (e/(Gamma*j)) hr
  hPower (divr_gt0 he0 hJpos).
have [K hK] := hSmall _ hdelta.
exists K=> i hi; rewrite hR.
apply: le_trans (hEach _ (hs0 i) (hs1 i)).2 _.
have hh : `|s i-r| < delta.
  by rewrite /s addrAC subrr add0r normrN (ger0_norm (ltW (andP (hd i)).1)); exact: hK.
have hP := ler_wpM2l hJ (hPowerBound (s i) (hs0 i) hh).
have eDiv : (Gamma*j)*(e/(Gamma*j))=e by rewrite mulrC divfK ?gt_eqF.
rewrite !opprK mulrDr eDiv in hP.
by rewrite !eBound; exact hP.
Qed.
End InteriorQuadraticHalfBall.
