(** Federer (1969), 4.3.5, p. 442: transport the two-factor
    contraction identity through the graph of the joint map,
    using 4.3.2(7) and the projections of 4.3.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockLinearMaps
  AlternatingForms LipschitzUP MetricLocalLipschitzComposition
  CurrentSpaces CurrentDegreeTransport CurrentEuclideanLinearSmooth
  CurrentEvaluation FlatCurrentsUP SmoothCompactSet
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentLipschitzPushforwardExtensional MapSliceBallForm MapSliceImage
  MapSliceCurrent MapSliceDefinition MapSliceTopAction MapSliceSmoothLimit MapSliceContinuity
  SlicePropertiesImageContraction SliceGraphMaps SliceGraphCurrents
  SliceRectifiableTestBaire SlicePropertiesIntegral SliceIteratedProductForm
  SliceIteratedCutoffForms SliceIteratedTopTests SliceIteratedLinearContraction
  SliceIteratedLinearBallContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** Source for [slice_iterated_contraction_domain_agreement]: the
    maps in Federer 4.3.5, p. 441, are specified on U. Their
    contraction values agree when their maps agree on U, by
    4.3.1, p. 435, and the domain law of the image in 4.1.14,
    p. 371. Supporting lemma. *)
Lemma slice_iterated_contraction_domain_agreement (R : realType)
    (h2 : (1 + 1 : R) != 0) N d j (U : set (R_n R N))
    (hU : forall x, U x ->
      norm_domain_interior (inner_norm (@euclidean_inner_productP R N)) U x) :
  let X := R_n R N in
  let Y := R_n R d in
  let XN := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R N)) in
  let YN := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R d)) in
  forall (f g : X -> Y)
      (hf : @is_locally_metric_lipschitz R [the metricType R of XN] [the metricType R of YN] U f)
      (hg : @is_locally_metric_lipschitz R [the metricType R of XN] [the metricType R of YN] U g)
    (T : @current_space R h2 N U hU (j + d))
    (hT : @is_flat_current R h2 N (j + d) U hU T)
    (phi : Y -> A_m Y R^o d),
    (forall x, U x -> f x = g x) ->
    is_map_slice_bounded_baire_form h2 phi ->
    @map_slice_form_contraction R h2 N d j U hU f hf T hT phi =
    @map_slice_form_contraction R h2 N d j U hU g hg T hT phi.
Proof.
move=> X Y XN YN f g hf hg T hT phi hEq hPhi.
apply: (@current_values_extensional R h2 N j U hU)=> psi.
rewrite (map_slice_form_contraction_value hf hT hPhi)
  (map_slice_form_contraction_value hg hT hPhi) /map_slice_functional /map_slice_image.
pose Full := fun _ : Y => True.
pose hFull := fun (y : Y) (_ : Full y) =>
  @norm_full_domain_interior R Y (inner_norm (@euclidean_inner_productP R d)) y.
have he := @current_flat_lipschitz_pushforward_domain_agreement R h2 N d d
  U Full hU hFull f g (fun _ _ => Logic.I) (fun _ _ => Logic.I) hf hg hEq _
  (@map_slice_contraction_flat R h2 N d j U hU T psi hT).
by rewrite he.
Qed.

Section SliceIteratedGraphContraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n v k : nat.
Local Notation X d := (R_n R d).
Local Notation Norm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R d))).
Local Notation Full d := (fun _ : X d => True).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (Norm d) x).
Variable U : set (X N).
Hypothesis hU : forall x, U x -> norm_domain_interior (Norm N) U x.
Variables (f : X N -> X n) (g : X N -> X v) (h : X N -> X (n + v)).
Hypotheses (hf : @is_locally_metric_lipschitz R [the metricType R of M N] [the metricType R of M n] U f)
  (hg : @is_locally_metric_lipschitz R [the metricType R of M N] [the metricType R of M v] U g)
  (hh : @is_locally_metric_lipschitz R [the metricType R of M N] [the metricType R of M (n + v)] U h).
Hypotheses (hFirst : forall x, U x -> @euclidean_first_block R n v (h x) = f x)
  (hLast : forall x, U x -> @euclidean_last_block R n v (h x) = g x).

Local Notation m := (n + v)%N.
Local Notation L := (N + m)%N.
Local Notation V := (@slice_graph_domain R N m U).
Local Notation hV := (@slice_graph_domain_open R N m U hU).
Local Notation G := (@slice_graph_map R N m h).
Local Notation hGI := (@slice_graph_image R N m U h).
Local Notation hGL := (@slice_graph_lipschitz R N m U hU h hh).
Local Notation H := (@euclidean_last_block_map R N m).
Local Notation F := (hom_comp (@euclidean_first_block_map R n v) H).
Local Notation Q := (hom_comp (@euclidean_last_block_map R n v) H).
Local Notation smooth s := (current_euclidean_linear_smooth s hV).
Local Notation lip s := (map_slice_smooth_local_lipschitz (smooth s)).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation CV d := (@current_space R h2 L V hV d).
Local Notation flat d := (@is_flat_current R h2 N d U hU).
Local Notation flatV d := (@is_flat_current R h2 L d V hV).
Local Notation Ctr d j s hs T hT :=
  (@map_slice_form_contraction R h2 N d j U hU s hs T hT).
Local Notation CtrV d j s T hT :=
  (@map_slice_form_contraction R h2 L d j V hV s%function (lip s%function) T hT).
Local Notation D d := (@current_test_space R h2 d (Full d) (hFull d) d).
Local Notation tv d := (@current_test_value R h2 d (Full d) (hFull d) d).
Local Notation tr a b := (@current_degree_transport R h2 N U hU a b).
Local Notation trV a b := (@current_degree_transport R h2 L V hV a b).
Local Notation Push d T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 N L d U V
    hU hV G hGI hGL T hT).
Local Notation hPush d T hT := (@slice_graph_push_flat R h2 N m U hU h hh d T hT).
Local Notation Transport T := (tr (k + v + n) (k + m)
  (@slice_iterated_degree n v k) T).

(** Source for [slice_iterated_graph_naturality]: the
    contractions by the three maps in Federer 4.3.5, p. 442,
    pass through the same graph image, by 4.3.2(7), p. 438.
    Supporting lemma with the projection identity only on U. *)
Local Lemma slice_iterated_graph_naturality d j (P : Hom (X L) (X d))
    (s : X N -> X d) (hs : @is_locally_metric_lipschitz R
      [the metricType R of M N] [the metricType R of M d] U s)
    (hP : forall x, U x -> P (G x) = s x)
    (T : C (j + d)) (hT : flat (j + d) T)
    (phi : X d -> A_m (X d) R^o d)
    (hPhi : is_map_slice_bounded_baire_form h2 phi)
    (hS : flat j (Ctr d j s hs T hT phi)) :
  Push j (Ctr d j s hs T hT phi) hS =
    CtrV d j P (Push (j + d) T hT) (hPush (j + d) T hT) phi.
Proof.
pose s0 := fun x => P (G x).
pose hs0 := @metric_local_lipschitz_composition R
  [the metricType R of M N] [the metricType R of M L] [the metricType R of M d]
  U V G P hGI hGL (lip P).
have hEq := @slice_iterated_contraction_domain_agreement R h2 N d j U hU
  s s0 hs hs0 T hT phi (fun x hx => esym (hP x hx)) hPhi.
have hS0 : flat j (Ctr d j s0 hs0 T hT phi) by rewrite -hEq.
rewrite (@current_flat_lipschitz_pushforward_congruence R h2 N L j U V
  hU hV G hGI hGL _ _ hS hS0 hEq).
exact: (@federer_4_3_2_7_contraction R h2 N L j U hU V hV G hGI hGL
  d P (lip P) T hT phi hS0 (hPush (j + d) T hT) hPhi).
Qed.

(** Source for [slice_iterated_graph_degree]: the identification
    of the current's degree in Federer 4.3.5, p. 442, commutes
    with the original graph pushforward. *)
Local Lemma slice_iterated_graph_degree a b (e : a = b) (T : C a)
    (hT : flat a T) :
  Push b (tr a b e T) (map_slice_flat_degree_transport e hT) =
  trV a b e (Push a T hT).
Proof.
case: b / e.
exact: current_flat_lipschitz_pushforward_proof_independent.
Qed.

(** Source for [slice_iterated_ball_contraction]: the displayed
    identity T restricted h^#(p^* eta wedge q^* zeta)
    = (T restricted f^# eta) restricted g^# zeta in Federer
    4.3.5, p. 442. Here eta is a closed-ball form and zeta a smooth
    top-degree test. The Lipschitz data reduce to smooth projections
    of the graph by 4.3.2(7), using 4.3.7 for the graph retraction. *)
Theorem slice_iterated_ball_contraction (T : C (k + v + n))
    (hT : flat (k + v + n) T)
    (y : X n) r (zeta : D v)
    (hS : flat (k + v)
      (Ctr n (k + v) f hf T hT (map_slice_ball_form h2 y r))) :
  Ctr v k g hg (Ctr n (k + v) f hf T hT (map_slice_ball_form h2 y r))
    hS (tv v zeta) =
  Ctr m k h hh (Transport T)
    (map_slice_flat_degree_transport (@slice_iterated_degree n v k) hT)
    (slice_iterated_block_form h2 (map_slice_ball_form h2 y r) (tv v zeta)).
Proof.
pose eta := map_slice_ball_form h2 y r.
pose phi := slice_iterated_block_form h2 eta (tv v zeta).
pose S := Ctr n (k + v) f hf T hT eta.
pose X0 := Ctr v k g hg S hS (tv v zeta).
pose hJ := map_slice_flat_degree_transport (@slice_iterated_degree n v k) hT.
pose Y0 := Ctr m k h hh (Transport T) hJ phi.
have hEta := @map_slice_ball_form_baire R h2 n y r.
have hZ := slice_rectifiable_test_form_baire zeta.
have [hB hBVal] := slice_iterated_top_test_scalar zeta.
have hPhi : is_map_slice_bounded_baire_form h2 phi.
  rewrite /phi /eta slice_iterated_ball_formE hBVal
    slice_iterated_block_scalar_volume.
  exact: (@slice_scalar_volume_form_baire R h2 m _
    (slice_iterated_bounded_baire_block_product (slice_iterated_ball_indicator_baire _ _) hB)).
have hF x : U x -> F (G x) = f x.
  move=> hx; rewrite hom_compE.
  change (@euclidean_first_block R n v (@euclidean_last_block R N m (G x)) = f x).
  by rewrite slice_graph_last (@hFirst x hx).
have hQ x : U x -> Q (G x) = g x.
  move=> hx; rewrite hom_compE.
  change (@euclidean_last_block R n v (@euclidean_last_block R N m (G x)) = g x).
  by rewrite slice_graph_last (@hLast x hx).
have hH x : U x -> H (G x) = h x.
  move=> _; change (@euclidean_last_block R N m (G x) = h x).
  exact: slice_graph_last.
have hX0 : flat k X0.
  have [K hK] := hS; exists K.
  exact: (@federer_4_3_1_flat R h2 N v U hU g hg k K S hS (tv v zeta) hZ hK).
have hY0 : flat k Y0.
  have [K hK] := hJ; exists K.
  exact: (@federer_4_3_1_flat R h2 N m U hU h hh k K (Transport T) hJ phi hPhi hK).
have hGF := @slice_iterated_graph_naturality n (k + v) F f hf hF T hT eta hEta hS.
have hGX := @slice_iterated_graph_naturality v k Q g hg hQ S hS (tv v zeta) hZ hX0.
have hGY := @slice_iterated_graph_naturality m k H h hh hH (Transport T) hJ phi hPhi hY0.
pose TG := Push (k + v + n) T hT.
pose hTG := hPush (k + v + n) T hT.
have [K hK] := hTG.
have hFlatF : flatV (k + v) (CtrV n (k + v) F TG hTG eta).
  exact: ex_intro _ K (@federer_4_3_1_flat R h2 L n V hV F (lip F) (k + v)
    K TG hTG eta hEta hK).
have hGeom := @slice_iterated_linear_ball_contraction R h2 L n v k V hV K
  H TG hK hTG y r zeta hFlatF.
have hXpush : Push k X0 hX0 =
    CtrV v k Q (CtrV n (k + v) F TG hTG eta) hFlatF (tv v zeta).
  rewrite hGX.
  by move: (hPush (k + v) S hS); rewrite hGF=> hw; rewrite (Prop_irrelevance hw hFlatF).
have hYpush : Push k Y0 hY0 =
    CtrV m k H (trV (k + v + n) (k + m) (@slice_iterated_degree n v k) TG)
      (map_slice_flat_degree_transport (@slice_iterated_degree n v k) hTG) phi.
  rewrite hGY.
  move: (hPush (k + m) (Transport T) hJ).
  rewrite (slice_iterated_graph_degree (@slice_iterated_degree n v k) hT)=> hw.
  by rewrite (Prop_irrelevance hw
    (map_slice_flat_degree_transport (@slice_iterated_degree n v k) hTG)).
have hPushEq : Push k X0 hX0 = Push k Y0 hY0 by rewrite hXpush hYpush.
have hPX := @slice_graph_section_push R h2 N m U hU h hh k X0 hX0
  (hPush k X0 hX0).
have hPY := @slice_graph_section_push R h2 N m U hU h hh k Y0 hY0
  (hPush k Y0 hY0).
change (X0 = Y0).
rewrite -hPX -hPY.
exact: current_flat_lipschitz_pushforward_congruence hPushEq.
Qed.

End SliceIteratedGraphContraction.
