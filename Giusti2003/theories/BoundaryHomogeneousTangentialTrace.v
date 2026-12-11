(** Giusti (2003), Theorem 10.5, p. 354, for a homogeneous
    constant-coefficient equation. On a smaller patch the
    tangential derivative has the same flat zero condition,
    represented by the actual compact test approximation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormHigherCurveDerivativeUP DifferenceQuotientBasics NormDifferentialUP NormClassOneUP
  NormRegularity CurrentMapDifferential EuclideanRankOneInner EuclideanCoordinateMetric
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP VectorDaniellPairingMeasurability VectorDaniellHypotheses
  ExtendedRealOrderLimit EllipticSystemForms EllipticTestExtension EllipticL2 EllipticL2SquaredIntegral
  SymmetricForms SymmetricOperatorNorm RealMetricBackground BorelFunctionUP EuclideanAdditiveGroup.
From Federer Require Import TotalScalarLpUP FieldCoordinateFunctional RadialHolderExtensionPolar NormRegularityOperations.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryTangentialTraceStep BoundaryWeakGradientOnPatch BoundarySquareRestriction
  BoundaryQuotientComponentBound BoundaryScalarProjectionMoment BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundarySmallPositiveSteps BoundaryActualTraceErrors BoundaryHomogeneousPrincipalQuotients
  BoundaryHomogeneousFieldDerivative.
From Federer Require Import MeasurableTotalBasic SummableRealArithmetic BorelFunctionBasic Bilinear.
From Giusti2003 Require Import BoundaryVolumePatchFromApproximation BoundarySupportShift.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomogeneousTangentialTrace.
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
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation YN := (real_norm_metric_space GY).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Mf T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation MY f a := (Mf YT f /\ I (SqY f) a).
Local Notation MH f a := (Mf HT f /\ I (SqH f) a).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation D f := (@current_map_differential R n.+1 k setT f).
Hypotheses (hHalf : measure_measurable Leb half) (hSepY : is_separable_normed_space GY)
  (hSepH : is_separable_normed_space GH).
Variables (eta : X -> R^o) (J : X -> Hom X R^o) (L : R).
Hypotheses (hEta : is_norm_class_one_field NX NS setT eta J)
  (hInf : norm_class_all_orders GX GS half eta)
  (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).
Variables (domain K : set E).
Hypotheses (hDomain : forall x, domain x -> norm_domain_interior NX domain x)
  (hK : compact K) (hKD : K `<=` domain)
  (hOff : forall x, ~ K x -> eta x = 0 /\ J x = 0).
Local Notation P := (half `&` domain).
Local Notation e := (@coordinate_basis R n.+1).
Local Notation Q b t f := (difference_quotient_dir f b t).
Variables (A : S_m H R^o 2) (M c : R).
Local Notation rank_one := (@euclidean_rank_one_hom R n.+1 k).
Local Notation alpha := (c/2).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Hypotheses (hM : 0 < M) (hA : (op A <= M%:E)%E) (hc : 0 < c)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank_one v w) (rank_one v w)).
Variables (u : X -> Y) (F : X -> H).
Local Notation cut s t := (fun x => eta x*:Q (e (lift ord0 s)) t F x).
Hypothesis hWeak : forall theta, is_elliptic_system_test P theta ->
  I (fun x => elliptic_form_value A (F x) (D theta x)) 0.

Variable s : 'I_n.
Local Notation i := (lift ord0 s).
Variable U : set E.
Hypotheses (hUH : U `<=` half) (hUM : measure_measurable Leb U)
  (hU : forall x, U x -> norm_domain_interior NX U x)
  (hPlateau : forall x, U x -> eta x = 1 /\ J x=0).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation nu := (measure_restrict Leb U).
Local Notation hn := (measure_restrict_is_measure hLeb U).
Local Notation Lp := (total_scalar_lp nu (2:R)%:E).
Local Notation W j := (has_weak_derivative hU (gt_one_coordinate_multiindex j)).
Variable mass : R.
Hypotheses (hMass : 0 <= mass) (hMassE : nu setT=mass%:E).

Theorem giusti_10_5_homogeneous_tangential_trace (theta : nat -> X -> Y)
    (a b : R) (a_j b_j : nat -> R) :
  (forall j, is_elliptic_system_test half (theta j)) -> MY u a -> MH F b ->
  (forall j, MY (fun x => theta j x-u x) (a_j j)) ->
  (forall j, MH (fun x => D (theta j) x-F x) (b_j j)) -> Lim a_j -> Lim b_j ->
  let C1 := 2*((2*M+1)/alpha+1) in
  exists (v : X -> Y) (Dv : X -> H) (psi : nat -> X -> Y) (p_j q_j : nat -> R) (a0 b0 : R),
    (forall l, W i (fun x => u x l) (fun x => v x l)) /\
    (forall d l, W i (fun x => F x (e d) l) (fun x => Dv x (e d) l)) /\
    (forall d l, W d (fun x => v x l) (fun x => Dv x (e d) l)) /\
    (forall j, is_elliptic_system_test half (psi j)) /\
    (forall j, MY (fun x => psi j x-v x) (p_j j)) /\
    (forall j, MH (fun x => D (psi j) x-Dv x) (q_j j)) /\ Lim p_j /\ Lim q_j /\
    MY v a0 /\ MH Dv b0 /\ a0+b0 <= (1+2*(C1+1)*L^+2)*b /\
    (forall f, is_elliptic_system_test U f -> I (fun x => elliptic_form_value A (Dv x) (D f x)) 0).
Proof.
move=> hTheta hu hF hVj hFj hLa hLb C1.
have [radius [hRadius hPrincipal]] := @giusti_10_5_homogeneous_principal_quotient_bound R n k
  hHalf hSepY hSepH eta J L hEta hInf hL hEtaB hJ domain K hDomain hK hKD hOff A M c hM hA hc hRank
  u F hWeak theta a b a_j b_j hTheta hu hF hVj hFj hLa hLb.
have [steps [hSteps hNullSteps]] := @giusti_10_5_small_positive_steps R radius hRadius.
have hFirst := @giusti_10_3_weak_gradient_on_patch R n k U hU hUM hUH
  u F theta mass a b a_j b_j hMass hMassE hu.1 hu.2 hF.1 hF.2 hTheta hVj hFj hLa hLb.
have [hU0 [aU [haU _]]] := @giusti_10_3_square_moment_restrict R E Y dotY hY Leb
  hLeb half U hUH hUM u a hu.1 hu.2.
have [hF0 [bU [hbU _]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb
  hLeb half U hUH hUM F b hF.1 hF.2.
have hbU0 : 0 <= bU.
  by move: (@total_integral_nonnegative R E nu _ _ hn (fun x => sqr_ge0 (NH (F x))) hbU); rewrite lee_fin.
have huL l : Lp (fun x => u x l).
  pose P := @field_coordinate_functional R k l.
  have hP (v : Y) : `|P v| <= NY v := @euclidean_coordinate_norm_bound R k l v.
  have [d [_ [_ h]]] := @giusti_10_3_scalar_projection_square R E Y dotY hY nu hn P (hom_linear P) hP u aU hU0 haU.
  exact h.
have hFL d l : Lp (fun x => F x (e d) l) /\ W d (fun x => u x l) (fun x => F x (e d) l).
  split; last exact: hFirst d l.
  exact: (@giusti_10_3_square_moment_entry_bound R E n.+1 k nu hn F hF0 bU (Num.sqrt bU)
    d l (sqrtr_ge0 _) hbU ltac:(by rewrite sqr_sqrtr)).1.
have hb0 : 0 <= b.
  by move: (@total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (NH (F x))) hF.2); rewrite lee_fin.
have hC1 : 0 <= C1.
  exact: mulr_ge0 (ler0n R 2) (addr_ge0 (divr_ge0 (addr_ge0 (mulr_ge0 (ler0n R 2) (ltW hM)) ler01)
    (divr_ge0 (ltW hc) (ler0n R 2))) ler01).
pose B := C1*L^+2*b.
have hB0 : 0 <= B := mulr_ge0 (mulr_ge0 hC1 (sqr_ge0 L)) hb0.
have hP j : exists q, I (SqH (cut s (steps j))) q /\ q <= B.
  have [ht hts] := andP (hSteps j).
  exact: (@hPrincipal s (steps j) ht hts).2.
have [v [Dv [psi [p_j [q_j [a0 [b0 [hU1 [hF1 [hV1 [hPsi [hPj [hQj [hLP [hLQ [hVV [hGG hB]]]]]]]]]]]]]]]]] :=
  @giusti_10_5_tangential_trace_step R n k s hSepY hSepH eta J L hEta hL hEtaB hJ U hUH hUM hU hPlateau
    steps radius mass hSteps hNullSteps hMass hMassE u F theta a b B a_j b_j hb0 hB0 hHalf hInf
    hTheta hu hF hVj hFj hLa hLb hP huL hFL.
have hErr j := @giusti_10_5_smooth_trace_errors_measurable R n.+1 k half v Dv (psi j) hSepY hSepH
  (hPsi j) hVV.1 hGG.1.
have hUP : U `<=` P.
  move=> x hx; split; first exact: (@hUH x hx).
  apply: hKD.
  case: (pselect (K x))=> // hOutside.
  have h := (@hOff x hOutside).1.
  rewrite (@hPlateau x hx).1 in h.
  have hFalse : (1:R)==0 by apply/eqP.
  by rewrite oner_eq0 in hFalse.
have hPO x (hx : P x) : norm_domain_interior NX P x.
  have [d1 [hd1 hN1]] := @giusti_8_5_flat_half_space_interior R n x hx.1.
  have [d2 [hd2 hN2]] := @hDomain x hx.2.
  exists (Order.min d1 d2); split; first by rewrite lt_min hd1 hd2.
  move=> y; rewrite lt_min=> /andP[hy1 hy2].
  exact (conj (hN1 y hy1) (hN2 y hy2)).
have hEqU f (hf : is_elliptic_system_test U f) : I (fun x => elliptic_form_value A (F x) (D f x)) 0.
  apply: hWeak; split.
  - have hFull := (@elliptic_test_whole_extension R n.+1 k U f hf).1.
    move=> j.
    exact: (@norm_class_open_restriction R X Y NX NY GX GY setT P f j (fun _ _ => Logic.I) hPO (hFull j)).
  have [C [hC [hCU hOffC]]] := hf.2.
  by exists C; split=> //; split; first exact: subset_trans hCU hUP.
have hEqV := @giusti_10_5_homogeneous_weak_partial_of_quadratic_fields R n.+1 k half U hUH hUM hU A
  i F Dv mass b b0 hMass hMassE hF.1 hF.2 hGG.1 hGG.2 hF1 hEqU.
exists v,Dv,psi,p_j,q_j,a0,b0.
split; first exact hU1.
split; first exact hF1.
split; first exact hV1.
split; first exact hPsi.
split; first exact (fun j => conj (hErr j).1 (hPj j)).
split; first exact (fun j => conj (hErr j).2 (hQj j)).
split; first exact hLP.
split; first exact hLQ.
split; first exact hVV.
split; first exact hGG.
have eB : b+2*(B+L^+2*b) = (1+2*(C1+1)*L^+2)*b by rewrite /B; ring.
by rewrite -eB; exact (conj hB hEqV).
Qed.
End BoundaryHomogeneousTangentialTrace.
