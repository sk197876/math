(** Menne (2013), first reduction in Theorem 3.4, p. 723.
    Pass the interior estimate through the actual quadratic
    approximation on a strictly smaller concentric ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanRankOneInner EuclideanHomInnerCharts FiniteCoordinates HomCompositionDeterminant Hom
  InnerNorm InnerNormInequalities InnerMetric RealNormUP NormMetric HilbertFormCompactness
  FiniteNormMetricPolish RealMetricBackground BorelFunctionUP SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms CurrentMapDifferential EllipticL2 EllipticInwardBalls
  EuclideanBallVolume InnerNormedTopology CoveringFamilyUP PartialNormPower RealPower RealPowerContinuity ExtendedPositivePower RecurrentContraction
  MeasureLpNorm SeparableTargetNormedMeasurability MeasurableNormedFunctionUP
  TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP FiniteLpLowerLimitFiniteness RestrictedFunctionMeasurability TotalScalarLpNormLaws
  MeasureLpNormUP InnerProductUP Bilinear
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence LatticeL1ApproximationLaws
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableTotalBasic
  PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpClosure.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation PotentialMorreyMollification.
From Giusti2003 Require Import DirichletEuclideanMeasurability BoundaryTraceDifferenceMoment
  BoundaryMeasurableScalarProduct BoundaryActualTraceErrors BoundaryWeakDerivativeRestriction.
From Menne2013 Require Import NearIdentityLoadNorm InteriorApproximationCorrection.
From Menne2013 Require Import InteriorLoneDifference InteriorValueLoneBound InteriorLoneRestriction
  InteriorLpAbsorption DirichletGradientCoordinateMoments.
From Menne2013 Require Import InteriorVectorApproximation InteriorCorrectedApproximant
  GeometricLpGradientLimit BallNearIdentitySolution.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorQuadraticEstimate.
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

Local Notation metricB := (@metric_open_ball R T).
Local Notation hB a r := (@elliptic_euclidean_ball_interior R m a r).
Local Notation Nh W := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation HN := (real_norm_metric_space GH).
Local Notation Lp W F := (measure_lp_norm (mu W) NH p (partial_function_total (F : T -> HN))).
Local Notation power := (-m%:R-1+m%:R/p).
Local Notation Val f := (fun x : T => NY (f x)).

Local Lemma choose_approximation_family (P : nat -> (X -> Y) -> (X -> H) -> Prop) :
  (forall i, exists v F, P i v F) -> exists v F, forall i, P i (v i) (F i).
Proof.
move=> hP.
have hPair i : exists q : (X -> Y)*(X -> H), P i q.1 q.2.
  have [v [F h]] := hP i; by exists (v,F).
have [q hq] := @boolp.choice nat _ _ hPair.
by exists (fun i => (q i).1),(fun i => (q i).2).
Qed.

Local Lemma ball_as_norm_domain a r : metricB a r = B a r.
Proof.
by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
Qed.

Local Lemma bound_square_root (a b s : R) :
  0 <= a -> 0 <= s -> 0 <= b -> a <= b*s^+2 ->
  Num.sqrt a <= Num.sqrt b*s.
Proof.
move=> ha hs hb h.
by rewrite -(ler_sqr (sqrtr_ge0 _) (mulr_ge0 (sqrtr_ge0 _) hs))
  exprMn !sqr_sqrtr.
Qed.

Theorem menne_3_4_quadratic_estimate_strict_inner_ball :
  exists (A0 : A) (eps Gamma : R),
    (forall v w, elliptic_form_value A0 v w=dot v w) /\ 0 < eps /\ 0 < Gamma /\
  forall (a : T) s r (coeff : X -> A) (u : X -> Y) (F : X -> H) j,
    0 < s -> s < r ->
    (forall x, B a s x -> (op (A0-coeff x)%R <= eps%:E)%E) ->
    (forall v w, is_borel_function (fun x : T => (elliptic_form_value (coeff x) v w : RT))) ->
    (forall l, L2 (B a r) (fun x => u x l)) ->
    (forall i l, L2 (B a r) (fun x => F x (ex i) l) /\
      has_weak_derivative (hU a r) (gt_one_coordinate_multiindex i) (fun x => u x l) (fun x => F x (ex i) l)) ->
    M (B a s) YT u -> I (B a s) (Val u) j -> M (B a (s/2)) HT F ->
    (forall phi, is_elliptic_system_test (B a s) phi -> I (B a s) (WE (B a s) coeff F phi) 0) ->
    L (B a (s/2)) p (Len F) /\ Nh (B a (s/2)) (Len F) <= Gamma*real_power s power*j.
Proof.
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have [A0 [eps0 [hRef [he0 hApprox]]]] := @menne_3_4_corrected_approximant_in_lp R n k p hp hmP.
have [A1 [eps1 [Gamma [hRef1 [he1 [hGamma hInterior]]]]]] := @menne_3_4_interior_gradient_estimate_in_lp R n k p hp hmP.
have eA : A1=A0.
  apply: sform_ext=> /tupleP [x t]; case/tupleP: t=> y t; rewrite (tuple0 t).
  change (elliptic_form_value A1 x y=elliptic_form_value A0 x y).
  by rewrite hRef1 hRef.
subst A1.
pose eps := Num.min eps0 eps1.
have he : 0 < eps by rewrite /eps lt_min he0 he1.
exists A0,eps,Gamma; split; first exact hRef.
split; first exact he.
split; first exact hGamma.
move=> a s r coeff u F j hs hsr hClose hBorel hu hWeak hUmeas hUval hF hEq.
pose W := B a s.
pose S := B a (s/2).
pose mass := @euclidean_unit_ball_volume R m*s^+m.
have hMass0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hs)).
have hMass : mu W setT=mass%:E.
  rewrite /measure_restrict setIT.
  have e : W = [set x : T | `|x-a| < s] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hSub : S `<=` W.
  move=> x hx; apply: lt_le_trans hx _.
  by rewrite ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl ltW.
have hSM := @gt_ball_lebesgue_measurable R m a (s/2).
have hClose0 x : W x -> (op (A0-coeff x)%R <= eps0%:E)%E.
  move=> hx; apply: le_trans (hClose x hx) _.
  by rewrite lee_fin /eps ge_min lexx.
have hClose1 x : W x -> (op (A0-coeff x)%R <= eps%:E)%E := hClose x.
have heB : 0 <= eps <= eps1 by rewrite (ltW he) /eps ge_min lexx orbT.
pose delta i := (1/2:R)^+i.
have hHalf : 0 < (1/2:R) < 1 by apply/andP; split; lra.
have hD i : 0 < delta i := exprn_gt0 _ (andP hHalf).1.
have hSmall C e : 0 <= C -> 0 < e -> exists K, forall i, (K <= i)%N -> C*delta i < e.
  move=> hC hee.
  have [K hK] := @geometric_contraction_small R (1/2) C e hHalf hC hee.
  exists K=> i hi.
  have hPow := ler_wiXn2l (ltW (andP hHalf).1) (ltW (andP hHalf).2) hi.
  rewrite /delta mulrC; exact: le_lt_trans (ler_wpM2r hC hPow) hK.
have hApproxEach i := hApprox a s r (delta i) coeff u F hs hsr (hD i) hClose0 hBorel hu hWeak hEq.
have [v [G hData]] := @choose_approximation_family _ hApproxEach.
have hSepY := @finite_norm_metric_separable R Y NY (inner_norm_real_norm hY) _ ey (@coordinate_basisP R k).
have hValue i : exists J, I W (Val (v i)) J /\
    J <= j + Num.sqrt mass * Num.sqrt (2*(1+16*s^+2)*k%:R)*delta i.
  have [b [c [t [hv [hDv [hG [hGp [hb [hErrG [hc [hcCap [hErrV [ht [htCap hTest]]]]]]]]]]]]]] := hData i.
  have hvM := @giusti_10_61_euclidean_value_measurable R T k (mu W) (hm W) (v i) (fun l => (hv l).2.1).
  have hErrVM := @giusti_10_5_actual_field_difference_measurable R T Y (@euclidean_inner_product R k)
    hY (mu W) (hm W) hSepY u (v i) hUmeas hvM.
  have hErrVQ : I W (SqY (fun x => u x-v i x)) t.
    apply: (measure_integral_graph_equivalent _ ht)=> x z.
    by rewrite !real_total_integrand_graph -(inner_normN hY (u x-v i x)) opprB.
  have [L [hL hLB]] := @menne_3_4_quadratic_value_lone_bound R T Y (@euclidean_inner_product R k)
    hY (mu W) (hm W) (fun x => u x-v i x) t mass hMass0 hMass hErrVM hErrVQ.
  have [J [hJ hJB]] := @menne_3_4_value_lone_difference R T Y (@euclidean_inner_product R k) hY
    k ey (@coordinate_basisP R k) (mu W) (hm W) u (fun x => u x-v i x) j L hUmeas hErrVM hUval hL.
  have e : (fun x => NY (u x-(u x-v i x)))=Val (v i) by apply: funext=> x; rewrite opprB addrCA subrr addr0.
  rewrite e in hJ.
  exists J; split; first exact hJ.
  have ht0 : 0 <= t.
    have hi := @total_integral_nonnegative R T (mu W) _ _ (hm W) (fun x => sqr_ge0 (NY (v i x-u x))) ht.
    by move: hi; rewrite lee_fin.
  have hT0 : 0 <= 2*(1+16*s^+2)*k%:R :=
    mulr_ge0 (mulr_ge0 (ler0n R 2) (addr_ge0 ler01 (mulr_ge0 (ler0n R 16) (sqr_ge0 s)))) (ler0n R k).
  have hRoot := @bound_square_root t _ (delta i) ht0 (ltW (hD i)) hT0 htCap.
  by apply: le_trans hJB _; rewrite lerD2l -mulrA; exact: le_trans hLB (ler_wpM2l (sqrtr_ge0 mass) hRoot).
have hErrGrad i : exists c, I S (SqH (fun x => G i x-F x)) c /\
    Num.sqrt c <= Num.sqrt (34*k%:R)*delta i.
  have [b [c [t [hv [hDv [hG [hGp [hb [hErrG [hc [hcCap _]]]]]]]]]]] := hData i.
  have [c0 [hc0 /andP[hc00 hc0Cap]]] := @menne_3_4_nonnegative_moment_restrict R T Leb hLeb W S
    (SqH (fun x => G i x-F x)) c hSub hSM (fun _ => sqr_ge0 _) hc.
  exists c0; split; first exact hc0.
  exact: (@bound_square_root c0 (34*k%:R) (delta i) hc00 (ltW (hD i))
    (mulr_ge0 (ler0n R 34) (ler0n R k)) (le_trans hc0Cap hcCap)).
have hEach i : L S p (Len (G i)) /\
    Nh S (Len (G i)) <= Gamma*real_power s power*j
      + (Gamma*real_power s power*Num.sqrt mass*Num.sqrt (2*(1+16*s^+2)*k%:R))*delta i.
  have [b [c [t [hv [hDv [hG [hGp [hb [hErrG [hc [hcCap [hErrV [ht [htCap hTest]]]]]]]]]]]]]] := hData i.
  have [J [hJ hJB]] := hValue i.
  have hvM := @giusti_10_61_euclidean_value_measurable R T k (mu W) (hm W) (v i) (fun l => (hv l).2.1).
  have hZ : M W HT (fun _ => 0) := @measurable_total_constant R T HT (mu W) (hm W) 0.
  have eZero : Len (fun _ => 0) = (fun _ => 0) by apply: funext=> x; rewrite inner_norm0.
  have hZp : L W p (Len (fun _ => 0)) by rewrite eZero; exact: (@total_scalar_lp_zero R T (mu W) (hm W) p%:E hp1).
  have eW := ball_as_norm_domain a s.
  have hWP : (forall x, metricB a s x -> (op (A0-coeff x)%R <= eps%:E)%E) by rewrite eW.
  have hv0 : (forall l, L2 (metricB a s) (fun x => v i x l)) by rewrite eW.
  have hDV0 j0 l : has_weak_derivative (hB a s) (gt_one_coordinate_multiindex j0)
      (fun x => v i x l) (fun x => G i x (ex j0) l).
    have hWSub : metricB a s `<=` W by rewrite eW.
    exact: (@giusti_10_3_weak_derivative_restrict R m (metricB a s) W (hB a s) (hU a s) hWSub
      1%N (gt_one_coordinate_multiindex j0) _ _ (hDv j0 l)).
  have hLR := (@gt_ball_lp_restriction R m a p (s/2) s (Len (G i)) hp1
    ltac:(by rewrite ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl ltW) hGp).1.
  have eW0 : metricB a s = W := eW.
  rewrite -eW0 in hvM hJ hZ hZp.
  rewrite -eW in hG hb hGp hTest.
  have hTest0 phi : is_elliptic_system_test (metricB a s) phi ->
    exists l, I (metricB a s) (WE (metricB a s) coeff (G i) phi) l /\
      I (metricB a s) (fun x => dot (0:H) (d (metricB a s) phi x)) l.
    move=> hPhi; exists 0; split; first exact: hTest.
    apply: (measure_integral_graph_equivalent _ (@real_total_zero_integral R T (mu (metricB a s)) (hm (metricB a s))))=> x z.
    by rewrite !real_total_integrand_graph (bil0l (inner_bilinear hH)).
  have hI := @hInterior a s eps coeff (v i) (G i) (fun _ => 0) b J hs heB hWP hBorel
    hv0 hDV0 hvM hJ hG hb hGp hZ hZp hTest0.
  have hZer := @total_scalar_lp_norm_zero R T (mu W) (hm W) p%:E hp1.
  rewrite (ball_as_norm_domain a (s/2)) eW eZero /finite_total_scalar_lp_norm hZer /= addr0 in hI.
  split; first exact hLR.
  have h := le_trans hI (ler_wpM2l (ltW hGamma) (ler_wpM2l (real_power_nonnegative _ _) hJB)).
  have e0 : Gamma*(real_power s power*(j+Num.sqrt mass*Num.sqrt (2*(1+16*s^+2)*k%:R)*delta i)) =
    Gamma*real_power s power*j + (Gamma*real_power s power*Num.sqrt mass*Num.sqrt (2*(1+16*s^+2)*k%:R))*delta i by ring.
  by rewrite e0 in h.
have hGR i : M S HT (G i).
  have [b0 [c0 [t0 [hv [hDv [h [_ _]]]]]]] := hData i.
  have e : measure_restrict (mu W) S = mu S.
    apply: funext=> E; rewrite /measure_restrict; congr (Leb _).
    by apply/seteqP; split=> x; [move=> []|move=> [hx hE]; split; [exact: hSub|split]].
  by rewrite -e; exact: (@measurable_function_for_restricted_measure R T HT (mu W) (hm W) S _ h).
have hBase := @hom_rank_one_baseP R X Y m k ex (@coordinate_basisP R m) ey (@coordinate_basisP R k).
have hComplete := @finite_norm_metric_complete R H NH GH _ _ hBase.
have [D [hD0 hDense]] := @finite_norm_metric_separable R H NH GH _ _ hBase.
have hGnorm (P : X -> H) : M S HT P -> is_measurable_normed_function (mu S) (partial_function_total (P : T -> HN)).
  move=> hP.
  apply: (@separable_target_measurable_normed R T H NH GH D (mu S) (hm S) _ hD0 hDense).
  exact: (@elliptic_inner_norm_measurable R T (mu S) H dot hH _ (hm S) hP).
have [b hbData] := @boolp.choice nat R _ hErrGrad.
have hb i := (hbData i).1.
have hCon e : 0 < e -> exists K, forall i, (K <= i)%N -> Num.sqrt (b i) < e.
  move=> hTol.
  have [K hK] := hSmall _ _ (sqrtr_ge0 (34*k%:R)) hTol.
  exists K=> i hi; exact: le_lt_trans (hbData i).2 (hK i hi).
pose C := Gamma*real_power s power*j.
have hEst e : 0 < e -> exists K, forall i, (K <= i)%N -> (Lp S (G i) <= (C+e)%:E)%E.
  move=> hTol.
  have h0 : 0 <= Gamma*real_power s power*Num.sqrt mass*Num.sqrt (2*(1+16*s^+2)*k%:R) :=
    mulr_ge0 (mulr_ge0 (mulr_ge0 (ltW hGamma) (real_power_nonnegative _ _)) (sqrtr_ge0 _)) (sqrtr_ge0 _).
  have [K hK] := hSmall _ _ h0 hTol.
  exists K=> i hi.
  rewrite (@menne_3_2_gradient_norm_of_length_lp R n k p hp S (G i) (hGR i) (hEach i).1) lee_fin.
  exact: le_trans (hEach i).2 (lerD (lexx _) (ltW (hK i hi))).
have hFinB := @menne_3_4_gradient_bound_from_quadratic_approximation R T H NH GH (mu S) (hm S)
  G F b p C hComplete hp1 (fun i => hGnorm _ (hGR i)) (hGnorm _ hF) hb hCon hEst.
have hF0 := @measure_lp_norm_nonnegative R T H NH GH (mu S) p (partial_function_total (F : T -> HN))
  (hm S) hp1 (hGnorm _ hF).1.
have hFin : Lp S F \is a fin_num.
  rewrite ge0_fin_numE; last exact hF0.
  exact: le_lt_trans hFinB (ltry _).
have eF := esym (fineK hFin).
have [hLP [hNorm _]] := @menne_3_2_gradient_lp_coordinates R T m k (mu S) (hm S) F p _ hp1 hF eF.
split; first exact hLP.
rewrite hNorm.
by move: hFinB; rewrite eF lee_fin.
Qed.
End InteriorQuadraticEstimate.
