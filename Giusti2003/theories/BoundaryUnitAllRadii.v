(** Giusti (2003), section 10.2, Theorem 10.7, p. 357.
    Extend the unit half-cube decay estimates to all inner radii.
    Above the fixed comparison radius use inclusion and the
    minimizing property of the mean. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom HomInnerCoordinates EuclideanStiefelInnerSplitting
  EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  EllipticFiniteTestIntegrals PartialFunctionBasic MeasurableFunctionUP RestrictedFunctionMeasurability FiniteBorelProductRestriction
  RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryTangentialDerivativeIteration BoundarySquareRestriction.
From Giusti2003 Require Import BoundaryUnitMomentDecay BoundaryFiniteGradientMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryUnitAllRadii.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation e := (@coordinate_basis R m).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation sq F := (fun x : X => (NH (F x))^+2).
Local Notation l := m./2.
Local Notation d := l.+2.
Variables (A : S_m H R^o 2) (M0 c a : R).
Hypotheses (hMC : 0 < M0) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation TD0 u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*1)) 0%N u F).
Local Notation s := (a^+l.+1*a^+d.+1).
Local Notation radius := (s / (2 * m%:R)).
Local Notation mass t := (t*(2*t)^+n).

Theorem giusti_10_7_unit_gradient_all_radii :
  exists C0 C1 : R, 0 <= C0 /\ 0 <= C1 /\
  forall (u : X -> Y) (F : X -> H) b, TD0 u F -> I (Q 1) (sq F) b ->
  forall t, 0 < t -> t <= 1 ->
  exists (vmean : 'I_m -> 'I_k -> R) b0 b1,
    (forall i j, I (Q t) (coord F i j) (vmean i j*mass t)) /\
    I (Q t) (sq F) b0 /\
    I (Q t) (fun x => \sum_i \sum_j (coord F i j x-vmean i j)^+2) b1 /\
    b0 <= C0*t^+m*b /\ b1 <= C1*t^+m.+2*b.
Proof.
have [S [T [hS [hT hSmall]]]] := @giusti_10_23_unit_gradient_moments R n k A M0 c a
  hMC hc ha ha1 hA hRank.
have hs : 0 < (s : R) by rewrite mulr_gt0 ?exprn_gt0.
have h2m : 0 < (2 * m%:R : R) by rewrite mulr_gt0 ?ltr0n.
have hR : 0 < (radius : R) := divr_gt0 hs h2m.
have hRi : 0 < radius^-1 by rewrite invr_gt0.
have hAdd j C : 0 <= C -> 0 <= C+(radius^-1)^+j.
  by move=> hC; exact: addr_ge0 hC (exprn_ge0 j (ltW hRi)).
exists (S+(radius^-1)^+m),(T+(radius^-1)^+m.+2).
split; first exact: hAdd m S hS.
split; first exact: hAdd m.+2 T hT.
move=> u F b hData hb t ht ht1.
have hb0 : 0 <= b.
  by move: (@total_integral_nonnegative R E (mu (Q 1)) _ _ (hM (Q 1))
    (fun x => sqr_ge0 (NH (F x))) hb); rewrite lee_fin.
have hSmallC j C : C*t^+j*b <= (C+(radius^-1)^+j)*t^+j*b.
  have h := lerD (lexx C) (exprn_ge0 j (ltW hRi)).
  rewrite addr0 in h.
  exact: (@ler_wpM2r R b hb0 _ _ (@ler_wpM2r R (t^+j) (exprn_ge0 j (ltW ht)) _ _ h)).
case: (leP t radius)=> htR.
- have [mean [b0 [b1 [hMean [hB0 [hB1 [hL0 hL1]]]]]]] := @hSmall u F b hData hb t ht htR.
  exists mean,b0,b1; split=> //; split=> //; split=> //.
  exact: (conj (le_trans hL0 (@hSmallC m S)) (le_trans hL1 (@hSmallC m.+2 T))).
have hBigC j C : 0 <= C -> b <= (C+(radius^-1)^+j)*t^+j*b.
  move=> hC.
  have e : (radius^-1)^+j*radius^+j = 1 by rewrite -exprMn mulVf ?gt_eqF // expr1n.
  have hP : radius^+j <= t^+j := lerXn2r j (ltW hR) (ltW ht) (ltW htR).
  have h0 := @ler_wpM2l R ((radius^-1)^+j) (exprn_ge0 j (ltW hRi)) _ _ hP.
  have hAdd0 : (radius^-1)^+j <= C+(radius^-1)^+j by rewrite lerDr.
  have h1 := @ler_wpM2r R (t^+j) (exprn_ge0 j (ltW ht)) _ _ hAdd0.
  have h := le_trans h0 h1.
  by rewrite e in h; move: (@ler_wpM2r R b hb0 _ _ h); rewrite mul1r.
have [hQt eVol] := @giusti_10_7_half_cube_volume R n t ht.
have eMass : mu (Q t) setT = (mass t)%:E by rewrite /measure_restrict setIT eVol.
have hSub := @giusti_10_7_half_cube_nested R n t 1 ht1.
pose half := [set x : E | 0 < @coordinate_head R n x].
have eHalf : half `&` @giusti_10_20_full_cube R n 1 = Q 1 :=
  @giusti_10_20_full_cube_half R n 1 ltr01.
have hQH : Q 1 `<=` half by rewrite -eHalf; move=> x hx; exact: hx.1.
have [_ [psi [a0 [a1 [aj [bj [_ [hF _]]]]]]]] := hData.
have hFM := @measurable_function_for_restricted_measure R E (inner_metric_space hH) (mu half) (hM half) (Q 1) _ hF.1.
rewrite (@measure_restrict_nested_subset R E Leb half (Q 1) hQH) in hFM.
have [hF0 [b0 [hB0 hbB]]] := @giusti_10_3_square_moment_restrict R E H _ hH
  Leb hm (Q 1) (Q t) hSub hQt F b hFM hb.
have hMass : 0 < mass t by rewrite mulr_gt0 ?exprn_gt0 ?mulr_gt0 ?ltr0n.
have [mean [b1 [hMean [hB1 h10]]]] := @giusti_10_7_finite_gradient_centred_moment R m k E (mu (Q t))
  (hM (Q t)) F (mass t) b0 hMass eMass hF0 hB0.
exists mean,b0,b1; split=> //; split=> //; split=> //; split.
- exact: le_trans hbB (@hBigC m S hS).
exact: le_trans h10 (le_trans hbB (@hBigC m.+2 T hT)).
Qed.
End BoundaryUnitAllRadii.
