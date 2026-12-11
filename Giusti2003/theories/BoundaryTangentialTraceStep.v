(** Giusti (2003), Theorem 10.5, p. 354. A tangential partial
    has an actual value and first weak gradient on the plateau and
    retains compact half-space approximation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric SphereIntegralParametric
  Hom NormHigherCurveDerivativeUP DifferenceQuotientBasics NormDifferentialUP NormClassOneUP NormRegularity
  SmoothCompactSet CompactNormDomainRadius ModuleQuotient SubspaceCarrier TotalScalarLpUP TotalScalarCutoff
  ReciprocalSequenceLimits
  CurrentMapDifferential EllipticSystemForms EllipticTestExtension
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic EllipticL2 SummableRealFunctionUP VectorDaniellPairingMeasurability VectorDaniellHypotheses
  ExtendedRealOrderLimit RealScalarOrderLimits RealErrorOrderLimit RealFiniteOrderLimitSum.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundaryCutoffQuotientApproximation
  BoundarySmoothTestMoments BoundaryTangentialFirstMoment BoundaryMeasurableDifferenceMoment.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevQuotientIntegration SobolevMixedWeakDerivative.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct DirichletValueGradientEmbedding BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryTangentialApproximation BoundaryTangentialJointBounds BoundaryActualTraceCluster
  BoundaryTangentialComponentIdentification BoundaryTraceFieldMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialTraceStep.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Variable s : 'I_n.
Local Notation ex := (@coordinate_basis R n.+1).
Local Notation i := (lift ord0 s).
Local Notation e := (ex i).
Hypotheses (hSepY : is_separable_normed_space (inner_norm_real_norm hY))
  (hSepH : is_separable_normed_space (inner_norm_real_norm hH)).
Variables (eta : X -> R^o) (J : X -> Hom X R^o) (L : R).
Hypotheses (hEta : is_norm_class_one_field NX NS setT eta J)
  (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).
Local Notation dQ t f := (difference_quotient_dir f e t).
Local Notation Zeta t f x := (hom_comp (@scalar_coefficient_linear_map R Y (dQ t f x)) (J x)).
Local Notation C t f := (fun x => eta x*:dQ t f x).
Local Notation G t f F := (@giusti_10_1_cutoff_gradient R E H eta (dQ t F) (fun x => Zeta t f x)).
Local Notation Vmoment f p := (M YT f /\ I (SqY f) p).
Local Notation Gmoment f p := (M HT f /\ I (SqH f) p).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation D f := (@current_map_differential R n.+1 k setT f).
Local Notation hmu := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) half).
Variable U : set E.
Hypotheses (hUH : U `<=` half) (hUM : measure_measurable Leb U)
  (hU : forall x, U x -> norm_domain_interior NX U x)
  (hPlateau : forall x, U x -> eta x = 1 /\ J x=0).
Local Notation nu := (measure_restrict Leb U).
Local Notation Lp := (total_scalar_lp nu (2:R)%:E).
Local Notation weak d := (@has_weak_derivative R n.+1 U hU 1%N (gt_one_coordinate_multiindex d)).
Local Notation Rscalar := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hmu).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R Rscalar S).
Local Notation J0 := [the finType of ('I_k + ('I_n.+1 * 'I_k))%type].
Local Notation Q0 := (@module_quotient R V (@giusti_ltwo_null_subspace R E mu hmu)).
Local Notation combine := (@giusti_10_5_value_gradient_coordinates R n.+1 k half).
Local Notation delta := (@gt_7_24_difference_quotient R n.+1).
Variables (steps : nat -> R) (radius mass : R).
Hypotheses (hSteps : forall j, 0 < steps j < radius)
  (hNullSteps : forall eps : R, 0 < eps -> exists j0, forall j, (j0 <= j)%N -> 0 < `|steps j| < eps)
  (hMass : 0 <= mass) (hMassE : nu setT=mass%:E).

Theorem giusti_10_5_tangential_trace_step (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y)
    (a b B : R) (a_j b_j : nat -> R) :
  0 <= b -> 0 <= B -> measure_measurable Leb half -> norm_class_all_orders GX GS half eta ->
  (forall j, is_elliptic_system_test half (theta j)) -> Vmoment u a -> Gmoment F b ->
  (forall j, Vmoment (fun x => theta j x-u x) (a_j j)) ->
  (forall j, Gmoment (fun x => D (theta j) x-F x) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  (forall j, exists c, I (SqH (fun x => eta x*:dQ (steps j) F x)) c /\ c <= B) ->
  (forall l, Lp (fun x => u x l)) ->
  (forall d l, Lp (fun x => F x (ex d) l) /\ weak d (fun x => u x l) (fun x => F x (ex d) l)) ->
  exists (v : X -> Y) (Dv : X -> H) (psi : nat -> X -> Y) (c_j d_j : nat -> R) (a0 b0 : R),
    (forall l, weak i (fun x => u x l) (fun x => v x l)) /\
    (forall d l, weak i (fun x => F x (ex d) l) (fun x => Dv x (ex d) l)) /\
    (forall d l, weak d (fun x => v x l) (fun x => Dv x (ex d) l)) /\
    (forall j, is_elliptic_system_test half (psi j)) /\
    (forall j, I (SqY (fun x => psi j x-v x)) (c_j j)) /\
    (forall j, I (SqH (fun x => D (psi j) x-Dv x)) (d_j j)) /\ Lim c_j /\ Lim d_j /\
    Vmoment v a0 /\ Gmoment Dv b0 /\ a0+b0 <= b+2*(B+L^+2*b).
Proof.
move=> hb0 hB0 hHalf hInf hTheta hu hF hV hF0 hLa hLb hPrincipal hValue hGradient.
have hE : normal e=0 by rewrite /coordinate_head /coordinate_basis ffunE eq_sym lift_eqF.
have he : NX e <= 1 by rewrite coordinate_basis_inner_norm.
pose c := Num.sqrt (b+2*(B+L^+2*b)).
have hc : 0 <= c := sqrtr_ge0 _.
have hC0 := addr_ge0 hb0 (mulr_ge0 (ler0n R 2) (addr_ge0 hB0 (mulr_ge0 (sqr_ge0 L) hb0))).
have c2 : c^+2=b+2*(B+L^+2*b) by rewrite /c (sqr_sqrtr hC0).
pose u0 j := C (steps j) u.
pose F0 j := G (steps j) u F.
have hBound j : exists p q, Vmoment (u0 j) p /\ Gmoment (F0 j) q /\ p+q <= c^+2.
  have ht : steps j != 0 by rewrite gt_eqF //; exact: (andP (hSteps j)).1.
  rewrite c2.
  exact: (@giusti_10_5_cutoff_difference_joined_bound R n k e (steps j) hE hSepY hSepH
    eta J L hEta hL hEtaB hJ u F theta a b B a_j b_j hHalf he ht hTheta hu hF hV hF0 hLa hLb (hPrincipal j)).
have hApprox j : exists phi p q,
    (forall k, is_elliptic_system_test half (phi k)) /\
    (forall k, I (SqY (fun x => phi k x-u0 j x)) (p k)) /\
    (forall k, I (SqH (fun x => D (phi k) x-F0 j x)) (q k)) /\ Lim p /\ Lim q.
  have [p [q [hC [hp [hq [hLp hLq]]]]]] := @giusti_10_5_cutoff_difference_approximation R n k e (steps j)
    hE hSepY hSepH eta J L hEta hL hEtaB hJ u F theta a_j b_j hInf hTheta hV hF0 hLa hLb.
  exists (fun k => C (steps j) (theta k)),p,q.
  exact (conj hC (conj (fun k => (hp k).2) (conj (fun k => (hq k).2) (conj hLp hLq)))).
have hBound0 j : exists p q, M YT (u0 j) /\ I (SqY (u0 j)) p /\ M HT (F0 j) /\ I (SqH (F0 j)) q /\ p+q <= c^+2.
  have [p [q [[hp hUp] [[hq hFq] hPQ]]]] := hBound j.
  exists p,q; exact (conj hp (conj hUp (conj hq (conj hFq hPQ)))).
have hUi x : half x -> norm_domain_interior NX half x := @giusti_8_5_flat_half_space_interior R n x.
have hCl := @giusti_10_5_actual_trace_cluster R n.+1 k half hUi u0 F0 c hc hBound0 hApprox.
destruct hCl as (vF & Gf & w & v & Dv & psi & c_j & d_j & hv0 & hDv0 & hNorm & hPsi & hVj & hGj & hLc & hLd & hRep & hCl).
destruct hRep as (wV & wF & hW & hV0 & hDv).
pose fs j := combine (vF j) (Gf j).
pose W := combine wV wF.
have hClose : forall (j0 : nat) (tests : seq {ffun J0 -> Q0}) (eps : R),
    0 < eps -> exists j, (j0 <= j)%N /\ forall y, y \in tests ->
    `|@giusti_product_pairing R _ J0 (@giusti_ltwo_quotient_pairing R E mu hmu) y (@giusti_ltwo_field_projection R E J0 mu hmu (fs j))-
      @giusti_product_pairing R _ J0 (@giusti_ltwo_quotient_pairing R E mu hmu) y (@giusti_ltwo_field_projection R E J0 mu hmu W)| < eps.
  move=> j0 tests eps heps; rewrite /W hW.
  exact (hCl j0 tests eps heps).
have hShift (K : smooth_compact_set GX U) : exists j0, forall j, (j0 <= j)%N ->
    forall x, smooth_compact_carrier K x -> U x /\ U (x+steps j*:e).
  have hK x (hx : smooth_compact_carrier K x) := @hU x (smooth_compact_in_domain K x hx).
  have [delta0 [hd0 hN]] := @norm_compact_uniform_domain_radius R X NX GX U (smooth_compact_carrier K)
    (smooth_compact_is_compact K) hK.
  have [j0 hj0] := @hNullSteps delta0 hd0.
  exists j0=> j hj x hx; split; first exact: smooth_compact_in_domain K x hx.
  apply: (@hN x (steps j*:e) hx).
  by rewrite inner_normZ coordinate_basis_inner_norm mulr1; exact: (andP (hj0 j hj)).2.
have hPart q (f : X -> R) : Lp f ->
    (forall K : smooth_compact_set GX U, exists k0, forall j, (k0 <= j)%N -> forall x, smooth_compact_carrier K x ->
      valF (fs j q) x = delta e (steps j) (total_scalar_cutoff U f) x) ->
    weak i f (valF (W q)).
  move=> hf hMatch.
  exact: (@giusti_10_5_tangential_component_of_joint_cluster R n.+1 J0 half U hHalf hUM hUH hU
    f mass q i fs W steps hMass hMassE hf hClose hNullSteps hMatch).
have vWeak l : weak i (fun x => u x l) (fun x => v x l).
  have eW : valF (W (inl l)) = fun x => v x l.
    by apply: funext=> x; rewrite /W /giusti_10_5_value_gradient_coordinates ffunE hV0.
  rewrite -eW; apply: hPart; first exact: hValue l.
  move=> K; have [j0 hJ0] := hShift K.
  exists j0=> j hj x hx; have [hx0 hx1] := hJ0 j hj x hx.
  have [hEta1 _] := @hPlateau x hx0.
  rewrite /fs /giusti_10_5_value_gradient_coordinates ffunE hv0 /u0 hEta1 scale1r.
  by rewrite /difference_quotient_dir /gt_7_24_difference_quotient !ffunE !total_scalar_cutoff_on.
have FWeak d l : weak i (fun x => F x (ex d) l) (fun x => Dv x (ex d) l).
  have eW : valF (W (inr (d,l))) = fun x => Dv x (ex d) l.
    by apply: funext=> x; rewrite /W /giusti_10_5_value_gradient_coordinates ffunE hDv.
  rewrite -eW; apply: hPart; first exact: (hGradient d l).1.
  move=> K; have [j0 hJ0] := hShift K.
  exists j0=> j hj x hx; have [hx0 hx1] := hJ0 j hj x hx.
  have [hEta1 hJx0] := @hPlateau x hx0.
  rewrite /fs /giusti_10_5_value_gradient_coordinates ffunE hDv0 /F0 /giusti_10_1_cutoff_gradient hEta1 scale1r.
  have eZ : Zeta (steps j) u x=0.
    rewrite hJx0; apply: hom_ext=> y; rewrite hom_compE !hom_zeroE.
    change ((0:R)*:dQ (steps j) u x=0).
    exact: scale0r.
  rewrite eZ addr0 /difference_quotient_dir hom_scaleE.
  have eSub (P T : H) (z : X) : ((P-T) z) = (P z) - (T z).
    have e0 : ((P-T) z)+(T z) = P z by rewrite -hom_addE subrK.
    by rewrite -e0 addrK.
  by rewrite eSub !ffunE /gt_7_24_difference_quotient !total_scalar_cutoff_on.
have gradientWeak d l : weak d (fun x => v x l) (fun x => Dv x (ex d) l).
  exact: (@gt_7_3_mixed_coordinate_weak_derivative R n.+1 U hU d i
    (fun x => u x l) (fun x => F x (ex d) l) (fun x => v x l) (fun x => Dv x (ex d) l)
    (hGradient d l).2 (vWeak l) (FWeak d l)).
have [a0 [b0 [hMV [haM [hMG [hbM hNorm0]]]]]] := @giusti_10_5_joined_field_moments R n.+1 k half wV wF v Dv hV0 hDv.
rewrite hW in hNorm0.
have hSize : a0+b0 <= b+2*(B+L^+2*b).
  rewrite -hNorm0 -c2 (ler_sqr (inner_norm_nonnegative _ _) hc).
  exact hNorm.
exists v,Dv,psi,c_j,d_j,a0,b0.
split; first exact vWeak.
split; first exact FWeak.
split; first exact gradientWeak.
split; first exact hPsi.
split; first exact hVj.
split; first exact hGj.
split; first exact hLc.
split; first exact hLd.
exact (conj (conj hMV haM) (conj (conj hMG hbM) hSize)).
Qed.
End BoundaryTangentialTraceStep.
