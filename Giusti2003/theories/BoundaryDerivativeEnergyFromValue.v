(** Giusti (2003), section 10.2, equations (10.20)–(10.21).
    Use the value estimate for the first differentiation, then
    the multiindex estimates for the derivatives of the gradient.
    The extra inverse square of the radius gives the total order. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom HomSpaceNormTopology FiniteNormMetricPolish VectorDaniellHypotheses
  EuclideanRankOneInner EllipticSystemForms EllipticTestExtension CurrentMapDifferential
  NormRegularityLocal NormRegularityOperations SymmetricForms SymmetricOperatorNorm SymmetricMultiIndices SymmetricIndexBounds
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryTangentialDerivativeIteration
  BoundaryLocalHalfCubeCaccioppoli BoundaryCaccioppoliIteration.
From Giusti2003 Require Import BoundarySummedDerivativeEnergy.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryDerivativeEnergyFromValue.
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
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation e := (@coordinate_basis R m).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Local Notation mu W := (measure_restrict Leb W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Variables (A : S_m H R^o 2) (M c a : R).
Hypotheses (hM : 0 < M) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation rad r j := (a^+j*r).
Local Notation TD0 r u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (rad r j)) 0%N u F).
Local Notation coeffCount := (((n * k + n * m * k)%N)%:R : R).
Local Notation normalCoeff := (c^-1*(k%:R*(coeffCount*M))).
Local Notation Cn := ((2*normalCoeff^+2+1)*n%:R).
Local Notation normalOrder alpha := (symmetric_multi_head (symmetric_indices_unbound alpha)).
Local Notation squareSum Z q := (fun x => \sum_(alpha : symmetric_indices m q) (NH (Z alpha x))^+2).

Theorem giusti_10_21_half_cube_derivative_energy_from_values :
  exists C : nat -> R, (forall q, 0 <= C q) /\ forall r : R, 0 < r ->
    forall (u : X -> Y) (F : X -> H) b0 q, (0 < q)%N ->
    TD0 r u F -> I (Q r) (fun x => (NY (u x))^+2) b0 ->
    let U := Q (rad r q.+2) in
    let hU := @giusti_10_7_half_cube_interior R n (rad r q.+2) in
    exists (Z : symmetric_indices m q -> X -> H) b,
      (forall alpha i j, has_weak_derivative hU alpha (coord F i j) (coord (Z alpha) i j)) /\
      I U (squareSum Z q) b /\ b <= (C q/r^+(2*q.+1))*b0.
Proof.
have hSep : is_separable_normed_space GH.
  have [d [f hF]] := @hom_space_finite_basis R X Y m (@coordinate_basis R m) (@coordinate_basisP R m)
    k (@coordinate_basis R k) (@coordinate_basisP R k).
  exact: (@finite_norm_metric_separable R H NH GH d f hF).
have [L [hL hStep]] := @giusti_10_20_scaled_half_cube_caccioppoli R n k A c M hc hM hA hRank hSep a ha ha1.
have [Ct [hCt hEstimate]] := @giusti_10_21_half_cube_multiindex_energy R n k A M c a hM hc ha ha1 hA hRank.
pose K q := \sum_(alpha : symmetric_indices m q) Cn^+(normalOrder alpha).
pose EC q := @giusti_10_21_caccioppoli_constant R a Ct q.
have h2 : 0 <= (2:R) by rewrite ler0n.
have hn : 0 <= (n%:R : R) by rewrite ler0n.
have hCn : 0 <= Cn := mulr_ge0 (addr_ge0 (mulr_ge0 h2 (sqr_ge0 _)) ler01) hn.
have hK q : 0 <= K q by apply: sumr_ge0=> i _; exact: exprn_ge0 _ hCn.
have hE q : 0 <= EC q := @giusti_10_21_caccioppoli_constant_nonnegative R a Ct hCt q.
pose C q := (K q*EC q/(a^+2)^+(2*q))*(M/c)*L^+2.
exists C; split.
- move=> q.
  have hA2 : 0 <= a^+2 by exact: sqr_ge0.
  have hD : 0 <= (a^+2)^+(2*q) := exprn_ge0 _ hA2.
  have hQ : 0 <= M/c := divr_ge0 (ltW hM) (ltW hc).
  exact: (mulr_ge0 (mulr_ge0 (divr_ge0 (mulr_ge0 (hK q) (hE q)) hD) hQ) (sqr_ge0 L)).
move=> r hr u F b0 q hq h0 hb0 U hU.
have [hWeak hData] := h0.
have hEq rho (hRho : 0 < rho) : half `&` @giusti_10_20_full_cube R n (rad rho 0%N) = Q rho.
  rewrite expr0 mul1r.
  exact: (@giusti_10_20_full_cube_half R n rho hRho).
have hEq0 : forall theta, is_elliptic_system_test (Q r) theta ->
  I half (fun x => elliptic_form_value A (F x) (D theta x)) 0.
  by move=> theta; rewrite -(hEq r hr); exact: hWeak.
have [psi [bU [bF [u_j [f_j [hu [hF [hPsi [hUj [hFj [hUL hFL]]]]]]]]]]] := hData.
have [bU0 [bF0 [hU0 [hF0 hBound]]]] :=
  @hStep r hr u F psi bU bF u_j f_j hEq0 hPsi hu hF hUj hFj hUL hFL.
have eU := EFin_inj (measure_integral_unique hU0 hb0).
rewrite eU in hBound.
pose s := a*r.
have hs : 0 < s by rewrite /s mulr_gt0.
have hs0 : s <= r by rewrite /s -{2}[r]mul1r (ler_pM2r hr); exact: ltW ha1.
have hSub := @giusti_10_7_half_cube_nested R n s r hs0.
have hSmall : TD0 s u F.
  split; last exact: hData.
  move=> theta; rewrite (hEq s hs)=> [hT].
  apply: hEq0.
  have hFull := (@elliptic_test_whole_extension R m k (Q s) theta hT).1.
  have [_ [W [hW [hWs hOff]]]] := hT.
  split.
  - move=> l; exact: (@norm_class_open_restriction R X Y NX NY GX GY setT (Q r) theta l
      (fun _ _ => Logic.I) (@giusti_10_7_half_cube_interior R n r) (hFull l)).
  by exists W; split=> //; split; first exact: subset_trans hWs hSub.
have hFsmall : I (Q s) (fun x => (NH (F x))^+2) bF0 by rewrite /s mulrC.
have hh := @hEstimate s hs u F bF0 q hq hSmall hFsmall.
have eSize : rad s q.+1 = rad r q.+2 by rewrite /s [a^+q.+2]exprSr; ring.
rewrite eSize in hh.
have [Z [b [hDer [hInt hB]]]] := hh.
exists Z,b; split=> //; split=> //.
have hcnz : c != 0 by rewrite gt_eqF.
have hbF : bF0 <= (M/c)*(L/r)^+2*b0.
  have hci : 0 <= c^-1 by rewrite invr_ge0; exact: ltW hc.
  have h := @ler_wpM2l R c^-1 hci _ _ hBound.
  have eL : c^-1*(c*bF0)=bF0.
    have e : c^-1*(c*bF0)=(c^-1*c)*bF0 by ring.
    by rewrite e mulVf // mul1r.
  have eR : c^-1*(M*(L/r)^+2*b0)=(M/c)*(L/r)^+2*b0 by ring.
  by rewrite eL eR in h.
have hFactor : 0 <= K q * (EC q/(rad s 1%N)^+(2*q)).
  by rewrite mulr_ge0 ?divr_ge0 // exprn_ge0 ?mulr_ge0 ?exprn_ge0 ?ltW.
change (is_true (b <= K q * ((EC q/(rad s 1%N)^+(2*q))*bF0))) in hB.
rewrite [K q * (_*bF0)]mulrA in hB.
apply: le_trans hB _.
have hTop := @ler_wpM2l R _ hFactor _ _ hbF.
apply: le_trans hTop _.
have eFactor : K q * (EC q/(rad s 1%N)^+(2*q))*((M/c)*(L/r)^+2*b0) =
    (C q/r^+(2*q.+1))*b0.
  rewrite /C /s expr1 [a*(a*r)]mulrA -expr2 exprMn exprMn mulnS exprD !invfM.
  ring.
by rewrite eFactor.
Qed.
End BoundaryDerivativeEnergyFromValue.
