(** Giusti (2003), section 10.3, the regular-boundary argument.
    Apply Theorems 10.10 and 10.12 to the flattened equation
    with a pure volume load. The resulting gradient moments
    control the differentiated coefficient term in (10.10). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanLebesgueDimensions FiniteCoordinates InnerProductUP InnerMetric InnerNorm InnerNormInequalities
  Hom RealNormUP HilbertFormCompactness VectorDaniellHypotheses FiniteNormMetricPolish HomCompositionDeterminant
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic SummableRealFunctionUP
  LatticeL1ApproximationLaws RadialHolderExtensionPolar
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms CurrentMapDifferential
  Bilinear RealMetricBackground BorelFunctionBasic BorelFunctionUP RealPower RealPowerExponentOrder.
From Giusti2003 Require Import BoundaryHalfCube BoundarySquareRestriction BoundaryActualTraceErrors
  BoundaryMatchingTraceSubtraction BoundaryGradientMorrey BoundaryGradientCampanato
  BoundaryCampanatoMeanMonotonicity DirichletGradientAssembly.
From Giusti2003 Require Import BoundaryHalfCubeRadiusExtension.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVolumeGradientEndpoint.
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
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation e := (@coordinate_basis R m).
Local Notation Form := (S_m H R^o 2).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z)).
Local Notation RT := (real_line_metric R).
Local Notation a := (@elliptic_form_value R H).
Variables (A : X -> Form) (A0 : Form).
Variables (outer L c M0 eta : R) (omega : R -> R).
Hypotheses (hOuter : 0 < outer) (hOuter1 : outer <= 1) (hL : 0 <= L)
  (hB : forall p q, is_borel_function (fun x : E => (a (A x) p q : RT)))
  (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= a A0 (rank v w) (rank v w))
  (hM0 : 0 < M0) (hEta : 0 < eta) (hEta1 : eta < 1)
  (hA0 : (op A0 <= M0%:E)%E).
Hypotheses (hOmega : forall s, 0 < s -> s < outer -> 0 <= omega s <= L*real_power s 1)
  (hFreeze : forall s, 0 < s -> s < outer -> forall x, Q s x -> (op (A0-A x)%R <= (omega s)%:E)%E)
  (hMod : forall eps, 0 < eps -> exists r, 0 < r /\
    forall s, 0 < s -> s < r -> (omega s)^+2 <= eps).
Local Notation zero := (fun _ : X => (0:H)).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).

Section VolumeData.
Variables (u g : X -> Y) (F : X -> H) (b0 B : R).
Hypotheses (hTrace : @giusti_10_32_flat_trace R n k u F) (hF : MH (Q outer) F b0)
  (hB0 : 0 <= B)
  (hWeak : forall s, 0 < s -> s < outer -> forall phi, is_elliptic_system_test (Q s) phi -> exists v : R,
    I half (fun x => a (A x) (F x) (D phi x)) v /\ I half (fun x => dotY (g x) (phi x)) v)
  (hLoad : forall s, 0 < s -> s < outer ->
    exists v, MY (Q s) g v /\ v <= B*real_power s m%:R).
Local Lemma giusti_10_13_volume_gradient_data beta s :
  0 < beta -> beta <= m%:R -> 0 < s -> s < outer ->
  exists q v, MH (Q s) zero q /\ MY (Q s) g v /\ q+s^+2*v <= B*real_power s beta.
Proof.
move=> hb hBm hs hS.
have [v [hv hV]] := @hLoad s hs hS.
have hv0 := @total_integral_nonnegative R E (mu (Q s)) _ _ (hm (Q s))
  (fun x => sqr_ge0 (NY (g x))) hv.2.
rewrite lee_fin in hv0.
have hs1 := le_trans (ltW hS) hOuter1.
have h2 : s^+2 <= 1 by rewrite -[1](@expr1n R 2) (ler_sqr (ltW hs) ler01).
exists 0,v; split.
- split; first exact (@measurable_total_constant R E HT (mu (Q s)) (hm (Q s)) 0).
  have e0 : (fun _ : E => (NH 0)^+2) = fun _ : E => (0:R).
    by apply: funext=> x; rewrite inner_norm0 expr0n.
  by rewrite e0; exact: (@real_total_zero_integral R E (mu (Q s)) (hm (Q s))).
split; first exact hv.
rewrite add0r.
apply: le_trans (@ler_wpM2r R _ hv0 _ _ h2) _.
rewrite mul1r.
apply: le_trans hV (@ler_wpM2l R _ hB0 _ _ _).
exact: (@real_power_exponent_order_below_one R s beta m%:R (ltW hs) hs1 hb hBm).
Qed.

Local Lemma giusti_10_13_volume_gradient_weak_eq s :
  0 < s -> s < outer -> forall phi, is_elliptic_system_test (Q s) phi -> exists v : R,
    I half (fun x => a (A x) (F x) (D phi x)) v /\
    I half (fun x => dotH (zero x) (D phi x)+dotY (g x) (phi x)) v.
Proof.
move=> hs hS phi ht.
have [v [hv hV]] := @hWeak s hs hS phi ht.
exists v; split; first exact hv.
apply: (measure_integral_graph_equivalent _ hV)=> x p.
by rewrite !real_total_integrand_graph (bil0l (inner_bilinear hH)) add0r.
Qed.

End VolumeData.

Theorem giusti_10_13_volume_gradient_raw_endpoint beta :
  0 < beta -> beta < m%:R ->
  exists C, 0 <= C /\
    forall (u g : X -> Y) (F : X -> H) b0 B,
      @giusti_10_32_flat_trace R n k u F -> MH (Q outer) F b0 ->
      0 <= B ->
      (forall s, 0 < s -> s < outer -> forall phi, is_elliptic_system_test (Q s) phi -> exists v : R,
        I half (fun x => a (A x) (F x) (D phi x)) v /\ I half (fun x => dotY (g x) (phi x)) v) ->
      (forall s, 0 < s -> s < outer -> exists v, MY (Q s) g v /\ v <= B*real_power s m%:R) ->
      forall s, 0 < s -> s <= outer ->
        exists q, MH (Q s) F q /\ q <= C*(b0+B)*real_power s beta.
Proof.
move=> hBeta hBetaM.
have hOm0 s hs hS := (andP (@hOmega s hs hS)).1.
have [t [K [ht [hT [hK hEst]]]]] :=
  @giusti_10_10_half_cube_gradient_morrey R n k A A0 hB c M0 eta hc hRank hM0 hEta hEta1 hA0
    outer beta hBeta hBetaM hOuter omega hOm0 hFreeze hMod.
pose w := (real_power t beta)^-1.
have hw : 0 <= w by rewrite /w invr_ge0; exact: real_power_nonnegative.
exists (K+w); split; first exact: addr_ge0 hK hw.
move=> u g F b0 B hTrace hF hB0 hWeak hLoad.
have h0 := @hEst u g F zero b0 B hTrace hF hB0
  (@giusti_10_13_volume_gradient_weak_eq g F hWeak)
  (fun s hs hS => @giusti_10_13_volume_gradient_data g B hB0 hLoad beta s hBeta (ltW hBetaM) hs hS).
have hb0 := @total_integral_nonnegative R E (mu (Q outer)) _ _ (hm (Q outer))
  (fun x => sqr_ge0 (NH (F x))) hF.2.
rewrite lee_fin in hb0.
pose R0 := K*(b0+B).
have hR0 : 0 <= R0 := mulr_ge0 hK (addr_ge0 hb0 hB0).
have hSmall s (hs : 0 < s) (hS : s < t) : exists q, MH (Q s) F q /\ q <= R0*real_power s beta.
  have [q [hq /andP[_ hBq]]] := @h0 s hs hS.
  by exists q.
move=> s hs hS.
have [q [hq hQ]] := @giusti_10_13_half_cube_raw_moment_extend R n H _ hH F outer t beta b0 R0
  ht hBeta hR0 hF hSmall s hs hS.
exists q; split; first exact hq.
apply: le_trans hQ (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ _).
rewrite /R0 -/w mulrDl.
apply: lerD (lexx _) _.
have hbB : b0 <= b0+B by rewrite lerDl.
rewrite [b0*w]mulrC.
exact: (@ler_wpM2l R w hw _ _ hbB).
Qed.

Theorem giusti_10_13_volume_gradient_centred_endpoint :
  exists C, 0 <= C /\
    forall (u g : X -> Y) (F : X -> H) b0 B,
      @giusti_10_32_flat_trace R n k u F -> MH (Q outer) F b0 ->
      0 <= B ->
      (forall s, 0 < s -> s < outer -> forall phi, is_elliptic_system_test (Q s) phi -> exists v : R,
        I half (fun x => a (A x) (F x) (D phi x)) v /\ I half (fun x => dotY (g x) (phi x)) v) ->
      (forall s, 0 < s -> s < outer -> exists v, MY (Q s) g v /\ v <= B*real_power s m%:R) ->
      forall s, 0 < s -> s <= outer ->
        exists L0 q, MH (Q s) (fun x => F x-L0) q /\ q <= C*(b0+B)*real_power s m%:R.
Proof.
have hm0 : 0 < (m%:R : R) by rewrite ltr0n.
have hExp : (m%:R : R) < m%:R+2*1 by rewrite mulr1 ltrDl ltr0n.
have [beta [t [K [hBeta [hBetaM [_ [ht [hT [hK hEst]]]]]]]]] :=
  @giusti_10_12_half_cube_gradient_campanato R n k A A0 hB c M0 eta hc hRank hM0 hEta hEta1 hA0
    outer 1 m%:R L omega hOuter (lexx _) hm0 hExp hL hOmega hFreeze hMod.
pose w := (real_power t m%:R)^-1.
have hw : 0 <= w by rewrite /w invr_ge0; exact: real_power_nonnegative.
pose K0 := 2*K+w.
exists K0; split; first exact: addr_ge0 (mulr_ge0 (ler0n R 2) hK) hw.
move=> u g F b0 B hTrace hF hB0 hWeak hLoad.
have hMdata s hs hS := @giusti_10_13_volume_gradient_data g B hB0 hLoad beta s hBeta (ltW hBetaM) hs hS.
have hSdata s (hs : 0 < s) (hS : s < outer) :
    exists L0 q v, MH (Q s) (fun x => zero x-L0) q /\ MY (Q s) g v /\
      q+s^+2*v <= B*real_power s m%:R.
  have [q [v [hq [hv hBv]]]] := @giusti_10_13_volume_gradient_data g B hB0 hLoad m%:R s hm0 (lexx _) hs hS.
  exists (0:H),q,v.
  have e0 : (fun x => zero x-(0:H)) = zero by apply: funext=> x; rewrite subr0.
  rewrite e0 subr0.
  exact (conj hq (conj hv hBv)).
have h0 := @hEst u g F zero b0 B B hTrace hF hB0 hB0
  (@giusti_10_13_volume_gradient_weak_eq g F hWeak) hMdata hSdata.
have hb0 := @total_integral_nonnegative R E (mu (Q outer)) _ _ (hm (Q outer))
  (fun x => sqr_ge0 (NH (F x))) hF.2.
rewrite lee_fin in hb0.
pose R0 := K*(b0+B+B).
have hR0 : 0 <= R0 := mulr_ge0 hK (addr_ge0 (addr_ge0 hb0 hB0) hB0).
have hSmall s (hs : 0 < s) (hS : s < t) :
    exists L0 q, MH (Q s) (fun x => F x-L0) q /\ q <= R0*real_power s m%:R.
  have [q [[avg [hMean hI]] /andP[_ hBq]]] := @h0 s hs hS.
  exists (build avg),q; split; last exact hBq.
  split; last exact hI.
  have [hSM _] := @giusti_10_7_half_cube_volume R n s hs.
  have hSub := @giusti_10_7_half_cube_nested R n s outer (ltW (lt_trans hS hT)).
  have [hFM _] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb (Q outer) (Q s)
    hSub hSM F b0 hF.1 hF.2.
  have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
    (@coordinate_basis R k) (@coordinate_basisP R k).
  have hSep := @finite_norm_metric_separable R H NH GH _ _ hBasis.
  exact: (@giusti_10_5_actual_field_difference_measurable R E H _ hH (mu (Q s)) (hm (Q s))
    hSep F (fun _ => build avg) hFM (@measurable_total_constant R E HT (mu (Q s)) (hm (Q s)) (build avg))).
move=> s hs hS.
have [L0 [q [hq hQ]]] := @giusti_10_13_half_cube_centred_moment_extend R n H _ hH F outer t m%:R b0 R0
  ht hm0 hR0 hF hSmall s hs hS.
exists L0,q; split; first exact hq.
apply: le_trans hQ (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ _).
rewrite /R0 -/w /K0 mulrDl.
have hB1 : b0+B+B <= 2*(b0+B) by lra.
have hTerm := @ler_wpM2l R _ hK _ _ hB1.
have hTerm0 : K*(2*(b0+B)) = 2*K*(b0+B) by rewrite mulrA [K*2]mulrC.
rewrite hTerm0 in hTerm.
apply: lerD hTerm _.
have hbB : b0 <= b0+B by rewrite lerDl.
rewrite [b0*w]mulrC.
exact: (@ler_wpM2l R w hw _ _ hbB).
Qed.
End BoundaryVolumeGradientEndpoint.
