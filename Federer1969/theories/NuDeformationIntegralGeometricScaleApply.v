(** Federer (1969), 4.2.13--14, pp. 410--411, modulo nu in
    4.2.26, p. 431. Pass from the estimated projections and
    ordinary homotopies to the modular flat size. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentSpaces
  CurrentBoundary CurrentMassSealed SmoothCompactSet MetricClosedBalls
  RectifiableCurrentApproximationUP FlatChainsModNuCongruence
  FlatChainsModNuSize FlatChainsModNuMass DeformationTheoremTranslation
  CubicalRetractionSymmetry AdmissibleDeformationUP
  AdmissibleDeformationPushforwardValue AdmissibleDeformationChainValue
  IntegralGeometricDeformationMap IntegralGeometricDeformationCore
  ExtendedRealOrderLimit RepresentingMeasureComparison MeasurePushforward
  NuDeformationTranslationIntegral NuDeformationIntegralGeometricOrdinaryBounds
  NuDeformationIntegralGeometricAdjustedEstimate
  NuDeformationIntegralGeometricUpperLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricScaleApply.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu j : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ET := (inner_metric_space ip).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation Ma p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation Fnu J p := (@nu_flat_size R h2 n Full hFull J nu p).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation Int J := (norm_domain_interior NX (smooth_compact_carrier J)).
Local Notation rectIn D p :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull D).
Local Notation ball c := (@metric_closed_ball R XT (0 : XT) c).
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypotheses (hgK : cancel g gi) (hgiK : cancel gi g).
Variable eps : R.
Hypothesis heps : 0 < eps.
Variable a : X.
Hypothesis hmn : (m < n)%N.
Local Notation Phi := (fun x : ET => (integral_geometric_chart g eps x : ET)).
Local Notation v := (integral_geometric_weight g eps a m).
Local Notation f := (integral_geometric_retraction g gi eps a m).
Local Notation hv := (integral_geometric_weight_admissible hg heps a hmn).
Local Notation hf :=
  (integral_geometric_retraction_admissible hg hgi hgK hgiK heps a hmn).
Local Notation hv1 := (integral_geometric_weight_le1 g eps a hmn).
Local Notation hid := (@integral_geometric_identity_admissible R n v hv hv1).
Local Notation adm p := (@is_admissible_degree_current R h2 n v p).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation wt p T hT := (W (measure_pushforward Phi
  (@deformation_variation R h2 n p T hT.1.1.1)) p a).
Local Notation Push p T hT :=
  (@admissible_degree_pushforward R h2 n n v hv f hf p T hT).
Local Notation H p T hT :=
  (@admissible_degree_deformation_chain R h2 n n v hv
    f (fun x : X => x) hf hid p T hT).
Local Notation coeff p := ((2 * Num.sqrt n%:R * eps * n%:R ^+ p)%R).
Local Notation upper := (@nu_deformation_geometric_eventual_upper R).
Variables D J : Index.
Variable c : R.
Hypothesis hDJ : smooth_compact_carrier D `<=` Int J.
Hypothesis hCJ : ball c `<=` Int J.
Hypothesis hMap : forall x, admissible_domain v x ->
  smooth_compact_carrier D x -> NX (f x) <= c /\ NX x <= c.
Hypothesis ha : @cubical_unit_cube R n a.
Variable S : C m.
Variables (Rs Bs : nat -> C m) (Qs As Cs : nat -> C j).
Hypotheses (hR : forall i, adm m (Rs i)) (hB : forall i, adm m (Bs i))
  (hQ : forall i, adm j (Qs i)) (hA : forall i, adm j (As i))
  (hC : forall i, adm j (Cs i)) (hQA : forall i, adm j (Qs i + As i))
  (hX : forall i, @is_admissible_current R h2 n v m (Rs i - Bs i)).

(** Source for [upper_order_scale]: the fixed positive scaling of
    the 4.2.13 mass estimates is compatible with the limit in
    Federer 4.2.26, p. 431. *)
Local Lemma upper_order_scale (u : nat -> \bar R) l d :
  (0 < d)%R -> (0 <= l < +oo)%E -> extended_order_limit u l ->
  upper (fun i => (d%:E * u i)%E) (d%:E * l)%E.
Proof.
move=> hd /andP [hl0 hl] hLim.
apply: nu_deformation_geometric_upper_limit.
  have hFin : l \is a fin_num by rewrite ge0_fin_numE.
  by rewrite -{1}(fineK hFin) -EFinM fin_numE.
exact: extended_order_limit_scale hd hLim.
Qed.

(** Source for [nu_deformation_integral_geometric_scale_apply]:
    the 4.2.13 projection bound of Federer, p. 410, and the
    straight homotopy estimates yield the common-compact
    bound for the actual modular class in 4.2.26, p. 431. *)
Lemma nu_deformation_integral_geometric_scale_apply
    (L M N : \bar R) :
  (0 <= M < +oo)%E -> (0 <= N < +oo)%E ->
  (forall i, rectIn D m (Rs i)) -> (forall i, rectIn D m (Bs i)) ->
  (forall i, rectIn D j (Qs i)) -> (forall i, rectIn D j (As i)) ->
  (forall i, rectIn D j (Cs i)) ->
  (forall i, bd j (Rs i - Bs i) = Qs i + As i + Cs i *+ nu) ->
  upper (fun i => Fnu D m (Rs i - S)) 0%E ->
  upper (fun i => Ma m (Bs i)) 0%E ->
  upper (fun i => Mnu m (Push m (Rs i) (hR i))) L ->
  (forall i, (wt m (Rs i) (hR i) < +oo)%E /\
    (wt j (Qs i) (hQ i) < +oo)%E /\
    (wt m (Bs i) (hB i) < +oo)%E /\
    (wt j (As i) (hA i) < +oo)%E) ->
  extended_order_limit (fun i => wt m (Rs i) (hR i)) M ->
  extended_order_limit (fun i => wt j (Qs i) (hQ i)) N ->
  extended_order_limit (fun i => wt m (Bs i) (hB i)) 0 ->
  extended_order_limit (fun i => wt j (As i) (hA i)) 0 ->
  (Fnu J m S <= L + (coeff m)%:E * M + (coeff j)%:E * N)%E.
Proof.
move=> hMF hNF hRR hBR hQR hAR hCR eBd hRS hMB hP hFin hRM hQN hBZ hAZ.
have hn : (0 < n)%N := leq_ltn_trans (leq0n _) hmn.
have hNp : (0 : R) < n%:R by rewrite ltr0n.
have hN0 p : (0 : R) < n%:R ^+ p by rewrite exprn_gt0.
have hC0 p : 0 < coeff p.
  by rewrite !mulr_gt0 ?heps ?ltr0n ?sqrtr_gt0 ?hN0.
have hZero : (0 <= (0 : \bar R) < +oo)%E.
  by change (((0 : R)%:E <= (0 : R)%:E < +oo)%E); rewrite lexx ltry.
have hBound p (T : C p) (hT : adm p T) :=
  @nu_deformation_integral_geometric_ordinary_bounds R h2 n
    g gi hg hgi hgK hgiK eps heps a m hmn p T hT.
have hPushB : upper (fun i => Ma m (Push m (Bs i) (hB i))) 0%E.
  have hU := upper_order_scale (hN0 m) hZero hBZ.
  rewrite mule0 in hU.
  apply: nu_deformation_geometric_upper_mono _ hU => i.
  exact: (@hBound m (Bs i) (hB i) (leqnn _) ha (hFin i).2.2.1).1.
have hHR : upper (fun i => Ma m.+1 (H m (Rs i) (hR i)))
    ((coeff m)%:E * M)%E.
  apply: nu_deformation_geometric_upper_mono _
    (upper_order_scale (hC0 m) hMF hRM) => i.
  exact: (@hBound m (Rs i) (hR i) (leqnn _) ha (hFin i).1).2.
have hHQ : upper (fun i => Ma m (H j (Qs i) (hQ i)))
    ((coeff j)%:E * N)%E.
  apply: nu_deformation_geometric_upper_mono _
    (upper_order_scale (hC0 j) hNF hQN) => i.
  exact: (@hBound j (Qs i) (hQ i) (leqnSn _) ha (hFin i).2.1).2.
have hHB : upper (fun i => Ma m.+1 (H m (Bs i) (hB i))) 0%E.
  have hU := upper_order_scale (hC0 m) hZero hBZ.
  rewrite mule0 in hU.
  apply: nu_deformation_geometric_upper_mono _ hU => i.
  exact: (@hBound m (Bs i) (hB i) (leqnn _) ha (hFin i).2.2.1).2.
have hHA : upper (fun i => Ma m (H j (As i) (hA i))) 0%E.
  have hU := upper_order_scale (hC0 j) hZero hAZ.
  rewrite mule0 in hU.
  apply: nu_deformation_geometric_upper_mono _ hU => i.
  exact: (@hBound j (As i) (hA i) (leqnSn _) ha (hFin i).2.2.2).2.
have hSum := nu_deformation_geometric_upper_add hRS
  (nu_deformation_geometric_upper_add
    (nu_deformation_geometric_upper_add
      (nu_deformation_geometric_upper_add hHR hHB)
      (nu_deformation_geometric_upper_add hHQ hHA))
    (nu_deformation_geometric_upper_add hP hPushB)).
have hSumAll := nu_deformation_geometric_upper_add hSum hMB.
rewrite !adde0 add0e [(_ + _) + L]addeC addeA in hSumAll.
apply: nu_deformation_geometric_upper_bound _ hSumAll => i.
have hD : smooth_compact_carrier D `<=` smooth_compact_carrier J.
  move=> x hx.
  exact: (@norm_domain_interior_member R X NX hNX _ x (@hDJ x hx)).
have hI := @nu_flat_size_mono R h2 n Full hFull nu D J m
  (Rs i - S) hD.
have hT := @nu_deformation_integral_geometric_adjusted_estimate R h2 n nu
  v hv hv1 f hf D J c hDJ hCJ hMap j (Rs i) (Bs i) (Qs i) (As i) (Cs i)
  (hR i) (hB i) (hQ i) (hA i) (hC i) (hQA i) (hX i)
  (hRR i) (hBR i) (hQR i) (hAR i) (hCR i) (eBd i).
have eS : S = (S - Rs i) + Rs i by rewrite subrK.
rewrite {1}eS.
apply: le_trans (@nu_flat_size_add_any R h2 n Full hFull nu J m _ _) _.
rewrite -[S - Rs i]opprB nu_flat_size_opp.
apply: le_trans (leeD hI hT) _.
by rewrite addeA.
Qed.
End NuGeometricScaleApply.
