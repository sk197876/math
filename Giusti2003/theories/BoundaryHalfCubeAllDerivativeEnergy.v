(** Giusti (2003), section 10.2, equation (10.21). Combine the
    concentric tangential estimates with the normal recovery on their
    common smaller half-cube. The resulting bound is uniform over
    radii and over the homogeneous solutions. *)
From mathcomp Require Import all_boot all_order all_algebra ring
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom HomSpaceNormTopology FiniteNormMetricPolish
  NormDifferentialUP CurrentMapDifferential EuclideanRankOneInner EllipticSystemForms EllipticLegendreSufficiency
  SymmetricForms SymmetricOperatorNorm MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralUniqueness MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP VectorDaniellHypotheses.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevMixedWeakDerivative.
From Giusti2003 Require Import BoundaryHalfCube BoundarySquareRestriction
  BoundaryWeakDerivativeRestriction BoundaryCaccioppoliIteration.
From Giusti2003 Require Import BoundaryHalfCubeCutoff BoundaryTangentialCommonPatch BoundaryHalfCubeRegularity
  BoundaryTangentialDerivativeIteration BoundaryHomogeneousNormalLayers.
From Giusti2003 Require Import BoundaryTangentialCaccioppoliIteration BoundaryNormalEnergyLayers.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeAllDerivativeEnergy.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation half := [set x : E | 0 < x ord0].
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation cube := (@giusti_10_20_full_cube R n).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation e := (@coordinate_basis R m).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation mu W := (measure_restrict Leb W).
Local Notation I rho f a := (is_measure_integral rho (real_total_integrand f) a%:E).
Local Notation SqF F := (fun x => (NH (F x))^+2).
Local Notation Isq r F a := (I (mu (Q r)) (SqF F) a).
Variables (A : S_m H R^o 2) (M c a : R).
Hypotheses (hM : 0 < M) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation rad r j := (a^+j*r).
Local Notation TData r j v F := (@giusti_10_5_homogeneous_trace_data R n k A (fun l => cube (rad r l)) j v F).
Local Notation Weak r j s := (has_weak_derivative (@giusti_10_7_half_cube_interior R n (rad r j)) (gt_one_coordinate_multiindex s)).
Local Notation coeffCount := (((n * k + n * m * k)%N)%:R : R).
Local Notation normalCoeff := (c^-1*(k%:R*(coeffCount*M))).
Local Notation Cn := ((2*normalCoeff^+2+1)*n%:R).

Theorem giusti_10_21_concentric_all_gradient_energy :
  exists Ct, 0 <= Ct /\ forall r : R, 0 < r ->
  forall (u : X -> Y) (F : X -> H) b0 d t, TData r 0%N u F -> Isq r F b0 ->
  let U := Q (rad r (d+t).+1) in
  let hU := @giusti_10_7_half_cube_interior R n (rad r (d+t).+1) in
  exists (v z : seq 'I_n -> X -> Y) (G Z : seq 'I_n -> X -> H),
    v [::]=u /\ G [::]=F /\
    (forall w s l, (size w < d+t)%N ->
      has_weak_derivative hU (gt_one_coordinate_multiindex (lift ord0 s))
        (fun x => v w x l) (fun x => v (s::w) x l)) /\
    @giusti_10_5_homogeneous_normal_layer R n k U hU A (d+t)%N v G /\
    @giusti_10_5_homogeneous_normal_chain R n k U hU d t v G z Z /\
    @giusti_10_5_homogeneous_normal_layer R n k U hU A d z Z /\
    forall w, (size w <= d)%N -> exists b, Isq (rad r (d+t).+1) (Z w) b /\
      b <= Cn^+t*((@giusti_10_21_caccioppoli_constant R a Ct (size w+t)%N/(rad r 1%N)^+(2*(size w+t)))*b0).
Proof.
have hSepH : is_separable_normed_space GH.
  have [d0 [b hb]] := @hom_space_finite_basis R X Y m (@coordinate_basis R m) (@coordinate_basisP R m)
    k (@coordinate_basis R k) (@coordinate_basisP R k).
  exact: (@finite_norm_metric_separable R H NH GH d0 b hb).
have [Ct [hCt hEstimate]] := @giusti_10_21_concentric_tangential_gradient_energy_uniform R n k A c M a
  hc hM ha ha1 hA hRank hSepH.
exists Ct; split=> // r hr u F b0 d t hu hb0 U hU.
have hRad j : 0 < rad r j by rewrite mulr_gt0 ?exprn_gt0.
have eRad j : rad r j.+1=rad r j*a by rewrite exprS; ring.
have hRadMono j : rad r j.+1 <= rad r j.
  rewrite eRad -{2}[(rad r j)]mulr1 (ler_pM2l (hRad j)).
  exact: ltW ha1.
have hQStep j := @giusti_10_7_half_cube_nested R n (rad r j.+1) (rad r j) (hRadMono j).
have hQSub j l : (j <= l)%N -> Q (rad r l) `<=` Q (rad r j).
  elim: l=> [|l ih] h.
  - by move: h; rewrite leqn0=> /eqP ->; exact: subset_refl.
  case: (eqVneq j l.+1)=> [->|hj]; first exact: subset_refl.
  have hjl : (j <= l)%N by rewrite -ltnS ltn_neqAle hj h.
  exact: subset_trans (hQStep l) (ih hjl).
have hQHalf rho : Q rho `<=` half.
  by move=> x hx; have /andP[hl _] := hx ord0; rewrite eqxx in hl.
have hQMeas j := @giusti_10_20_half_cube_measurable R n (rad r j).
have hUHalf : U `<=` half := hQHalf _.
have hUM : measure_measurable Leb U := hQMeas _.
have hChosen := @giusti_10_19_concentric_half_cube_regularity R n k A M c r a hM hc hr ha ha1 hA hRank 0%N 0%N u F hu.
destruct hChosen as (v & z0 & G & Z0 & ev & eG & hData & hV & hGrad & _ & _).
have hStart : Isq r (G [::]) b0 by rewrite eG.
have hTangential := @hEstimate r hr v G b0 hData hV hGrad hStart.
have eqPatch j : half `&` cube (rad r j) = Q (rad r j) := @giusti_10_20_full_cube_half R n (rad r j) (hRad j).
have hEq w phi : is_elliptic_system_test (Q (rad r (size w))) phi ->
  I (mu half) (fun x => elliptic_form_value A (G w x) (D phi x)) 0.
  by rewrite -eqPatch; exact: (hData w).1.
have hG w : exists b, is_measure_measurable_function (mu half) (partial_function_total (G w : E -> HT)) /\
  I (mu half) (SqF (G w)) b.
  have [_ [theta [p [q [p_j [q_j [_ [hg _]]]]]]]] := hData w.
  by exists q.
have hPartial w s i l : Weak r (size w).+1 (lift ord0 s) (fun x => G w x (e i) l) (fun x => G (s::w) x (e i) l).
  have hPrevious := @giusti_10_3_weak_derivative_restrict R m (Q (rad r (size w).+1)) (Q (rad r (size w)))
    (@giusti_10_7_half_cube_interior R n (rad r (size w).+1)) (@giusti_10_7_half_cube_interior R n (rad r (size w)))
    (hQStep (size w)) 1%N (gt_one_coordinate_multiindex i) _ _ (@hGrad w i l).
  exact: (@gt_7_3_mixed_coordinate_weak_derivative R m (Q (rad r (size w).+1))
    (@giusti_10_7_half_cube_interior R n (rad r (size w).+1)) (lift ord0 s) i
    (fun x => v w x l) (fun x => v (s::w) x l) (fun x => G w x (e i) l) (fun x => G (s::w) x (e i) l)
    (@hV w s l) hPrevious (@hGrad (s::w) i l)).
have hLayer := @giusti_10_5_tangential_derivatives_on_common_patch R n k U half (fun j => Q (rad r j)) A (d+t)%N
  hU hUM hUHalf (fun j => @giusti_10_7_half_cube_interior R n (rad r j))
  (fun j hj => @hQSub j (d+t).+1 (leq_trans hj (leqnSn _))) v G
  (fun w _ => hG w) (fun w _ => @hEq w) (fun w i l _ => @hGrad w i l) (fun w s i l _ => @hPartial w s i l).
pose energy j := (@giusti_10_21_caccioppoli_constant R a Ct j/(rad r 1%N)^+(2*j))*b0.
have hMoment w (hw : (size w <= d+t)%N) : exists b, I (mu U) (SqF (G w)) b /\ b <= energy (size w).
  have [b [hb hB]] := hTangential w.
  have [u0 [hM0 hu0]] := hG w.
  pose P := Q (rad r (size w).+1).
  have [hM1 _] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb half P
    (hQHalf _) (hQMeas _) (G w) u0 hM0 hu0.
  have [_ [q [hq hLe]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb P U
    (@hQSub (size w).+1 (d+t).+1 hw) hUM (G w) b hM1 hb.
  by exists q; split=> //; exact: le_trans hLe hB.
pose rho := rad r (d+t).+1.
pose mass := rho*(2*rho)^+n.
have h2 : 0 <= (2:R) by rewrite ler0n.
have hMass0 := mulr_ge0 (ltW (hRad (d+t).+1)) (exprn_ge0 n (mulr_ge0 h2 (ltW (hRad (d+t).+1)))).
have hMass : (mu U) setT=mass%:E.
  rewrite /measure_restrict setIT.
  exact: (@giusti_10_7_half_cube_volume R n rho (hRad (d+t).+1)).2.
have hStrong := @elliptic_legendre_hadamard_sufficiency R m k A c hc hRank.
have [z [Z [hChain [hLast hBound]]]] := @giusti_10_21_iterated_normal_gradient_energy R n k U hU hUM A mass c M
  hMass0 hMass hc (ltW hM) hA hStrong d t v G energy hLayer hMoment.
exists v,z,G,Z; split=> //; split=> //; split; last by split=> //; split=> //; split.
move=> w s l hw.
have hRestrict := @giusti_10_3_weak_derivative_restrict R m U (Q (rad r (size w).+1)) hU
  (@giusti_10_7_half_cube_interior R n (rad r (size w).+1))
  (@hQSub (size w).+1 (d+t).+1 (@leq_trans (d+t)%N (size w).+1 (d+t).+1 hw (leqnSn _))) 1%N (gt_one_coordinate_multiindex (lift ord0 s)) _ _ (@hV w s l).
exact hRestrict.
Qed.
End BoundaryHalfCubeAllDerivativeEnergy.
