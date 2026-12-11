(** Federer (1969), 4.5.9 (3), p. 494. Reduction on compact base
    sets to a compactly supported normal top current by multiplication
    with a smooth scalar that is one on an open neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormRegularity NormClassZeroTopology ScalarNormExtendedEmbedding
  InnerNorm InnerMetric InnerOwnNormTopology HomeomorphismUP
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates AlternatingForms AlternatingZero ZeroFormScalarProduct
  MultivectorDualSealed
  CurrentSpaces CurrentContraction CurrentTestFormProduct
  CurrentScalarCompactFunction LocallyNormalScalarContraction
  NormalCurrentsUP SmoothTestSpaces SmoothCompactSet CompactSupportFunctionUP
  SmoothCompactCutoffUP SmoothCompactCutoffSealed
  EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP
  MeasurableFunctionUP SummableRealFunctionUP PartialFunctionUP
  PartialDensityProduct MeasurableDensityProduct MeasurableGraphEquivalence
  ContinuousRealIntegrandMeasurable
  NormalTopCoefficient SubgraphCurrentHead SubgraphCurrentStatement
  SubgraphCoreCoareaTailLocalLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreCoareaTailCompact.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hP).
Local Notation hX := (inner_norm_real_norm hP).
Local Notation IZ := (inner_metric_space hP).
Local Notation EZ := (real_norm_metric_space hX).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation SR := (real_norm_metric_space hAbs).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation D m := (@current_test_space R h2 n setT hV m).
Local Notation tv m := (@current_test_value R h2 n setT hV m).
Local Notation E0 := (@current_smooth_space R h2 n setT hV 0).
Local Notation sv := (@current_smooth_value R h2 n setT hV 0).
Local Notation inc := (smooth_test_inclusion
  (@current_smooth_space_laws R h2 n setT hV 0)).
Local Notation cons gamma := (@current_contraction R h2 n 0 n setT hV gamma).
Local Notation prod gamma :=
  (@current_test_form_product R h2 n 0 n setT hV gamma).
Local Notation coeff := (@normal_top_coefficient R h2 n).
Local Notation zform := (@zero_form R X R^o).
Local Notation ed := (@MultivectorDual.evaluation R X n
  (@normal_top_unit_vector R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation hyp := (@subgraph_current_hypotheses R h2 n).

(** Source for [subgraph_core_coarea_weight_restriction]: the
    compact-support reduction in Federer 4.5.9 (3), p. 494, uses
    ordinary scalar contraction of the actual top-density action. *)
Local Lemma subgraph_core_coarea_weight_restriction (T : C) (f : X -> R)
    (gamma : E0) (chi : X -> R) :
  (forall x, sv gamma x = zform (chi x)) ->
  @subgraph_current_restriction R h2 n T f ->
  @subgraph_current_restriction R h2 n (cons gamma T)
    (fun x => chi x * f x).
Proof.
move=> hGamma hT phi.
rewrite current_contraction_evaluation.
have hCoeff x : coeff (prod gamma phi) x = chi x * coeff phi x.
  change (ed (tv n (prod gamma phi) x) = chi x * ed (tv n phi x)).
  by rewrite (@current_test_form_product_values R h2 n 0 n setT hV
    gamma phi x Logic.I) hGamma original_zero_form_wedge_scalar linearZ.
have e : (fun x => coeff (prod gamma phi) x * f x) =
    (fun x => coeff phi x * (chi x * f x)).
  apply: funext=> x.
  by rewrite hCoeff [chi x * coeff phi x]mulrC mulrA.
have hI := hT (prod gamma phi).
by rewrite e in hI.
Qed.

(** Source for [subgraph_core_coarea_tail_compact_localization]: the
    compact-support reduction opening the proof of Federer 4.5.9 (3),
    p. 494. The weighted height still satisfies the statement head,
    its top current is normal, and the two limits agree on an open
    neighbourhood of the prescribed compact set. *)
Theorem subgraph_core_coarea_tail_compact_localization (T : C)
    (f : X -> R) (K : set EZ) : hyp T f -> compact K ->
  exists (chi : X -> R) (P : C) (W : set X),
    is_smooth_compact_cutoff hX setT K chi /\ @open EZ W /\ K `<=` W /\
    hyp P (fun x => chi x * f x) /\
    @is_normal_current R h2 n setT hV n P /\
    forall x, W x ->
      subgraph_current_lower (fun y => chi y * f y) x =
        subgraph_current_lower f x /\
      subgraph_current_upper (fun y => chi y * f y) x =
        subgraph_current_upper f x.
Proof.
move=> [hf hT hNormal] hK.
pose Ks := @Build_smooth_compact_set R X NX hX setT K (fun _ _ => I) hK.
pose chi := @SmoothCompactCutoff.value R X NX hX n
  (@coordinate_basis R n) (@coordinate_basisP R n) setT Ks hV.
have hChi := @SmoothCompactCutoff.laws R X NX hX n
  (@coordinate_basis R n) (@coordinate_basisP R n) setT Ks hV.
have [W [hW [hKW hOne]]] := smooth_cutoff_neighbourhood_plateau hChi.
pose J := @real_function_support R EZ chi.
pose Js := @Build_smooth_compact_set R X NX hX setT J
  (smooth_cutoff_support_in_domain hChi) (smooth_cutoff_compact hChi).
have [gamma [hGamma _]] := @current_scalar_compact_function_exists
  R h2 n setT hV Js chi (smooth_cutoff_class hChi)
  (fun x => @real_function_zero_off_support R EZ chi x).
pose P := cons (inc gamma) T.
have hPnormal := @locally_normal_compact_scalar_contraction R h2 n setT hV
  n gamma T hNormal.
have hRestriction := @subgraph_core_coarea_weight_restriction
  T f (inc gamma) chi (fun x => hGamma x Logic.I) hT.
have hOwn : continuous (fun x : EZ => (chi x : SR)).
  move=> x.
  exact: (@norm_class_zero_continuous_at R X R^o NX (fun t : R => `|t|)
    hX hAbs setT chi x (norm_class_continuous (smooth_cutoff_class hChi 0%N))
    Logic.I).
have hTopology := inner_own_norm_homeomorphism hP.
have hId : continuous (fun z : IZ => (z : EZ)).
  exact: homeomorphism_continuous hTopology.
have hCont : continuous (fun x : IZ => (chi x : real_line_metric R)).
  apply/continuousP=> D hD.
  change (@open IZ ((fun z : IZ => (z : EZ)) @^-1`
    ((fun z : EZ => (chi z : SR)) @^-1`
      ((fun z : SR => (z : real_line_metric R)) @^-1` D)))).
  apply: ((@continuousP IZ EZ _).1 hId).
  apply: ((@continuousP EZ SR _).1 hOwn).
  exact: ((@continuousP SR (real_line_metric R) _).1
    (@scalar_norm_real_identity_continuous R) D hD).
have hMeas := @continuous_real_integrand_measurable R IZ Leb chi hLeb
  (euclidean_lebesgue_borel_regular R n) hCont.
have hWeighted : is_measure_measurable_function Leb
    (real_total_integrand (fun x => chi x * f x)).
  have hProd := @measurable_density_product R IZ Leb hLeb _ _ hMeas hf.
  apply: (measurable_function_graph_equivalent _ hProd)=> x z.
  rewrite partial_density_product_graph; split.
  - move=> [a [b [/real_total_integrand_graph <-
        [/real_total_integrand_graph <- h]]]].
    by apply/real_total_integrand_graph; rewrite EFinM.
  move/real_total_integrand_graph=> h.
  exists (chi x)%:E, (f x)%:E; split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  by rewrite -EFinM.
have hW' : @open IZ W.
  by move/continuousP: hId; apply.
have hEq y : W y -> chi y * f y = f y.
  by move=> hy; rewrite /chi (hOne y hy) mul1r.
have hLimits x (hx : W x) := @subgraph_core_coarea_tail_local_limits
  R n (fun y => chi y * f y) f W x hW' hx hEq.
exists chi, P, W.
split; first exact: hChi.
split; first exact: hW.
split; first exact: hKW.
split; last exact: (conj hPnormal hLimits).
by split; [exact: hWeighted | exact: hRestriction | exact: hPnormal.1].
Qed.

End SubgraphCoreCoareaTailCompact.
