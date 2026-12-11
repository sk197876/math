(** Federer (1969), 4.5.9 (10), p. 488. The projected variation
    estimates for the vertical and mixed contractions pass from
    smooth subgraphs to the original subgraph boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  AlternatingForms LipschitzUP CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion CurrentConstantFields CurrentContraction
  CurrentDegreeTransport CurrentRepresentableDegreeTransport
  CurrentRepresentableSmoothProducts CurrentWeakSequenceLimit
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  NormalCurrentsUP MeasurePushforward RadonCompactScalarIntegral
  CompactSupportFunctionUP FunctionLatticeUP
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopCoefficient
  SubgraphCurrentStatement SubgraphCurrentBoundary SubgraphGraphSupport
  SubgraphVerticalVariation SubgraphMixedContractionAction
  SubgraphMixedContractionVariation SubgraphSmoothingFunction
  SubgraphSmoothingSequence SubgraphSmoothingWeakBoundary
  SubgraphSmoothingBoundaryVariation SubgraphSmoothingConstantContraction
  SubgraphWeakContractions SubgraphProjectedTestBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphSmoothingBoundaryContractions.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation EX := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1)))).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation CB j := (@current_space R h2 n setT hV j).
Local Notation p := (@normal_top_projection R n).
Local Notation P := (fun x : EX => (p x : EZ)).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation e := (@subgraph_smoothing_scale R).
Local Notation smooth := (@subgraph_smoothed_current R h2 n).
Local Notation res := (@subgraph_current_restriction R h2 n).
Local Notation lip := (@is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT).
Local Notation alpha := (@normal_top_last_form R h2 n).
Local Notation V f := (@current_contraction R h2 (n + 1) 1 d setT hU
  alpha (S f)).
Local Notation castX Q := (@current_degree_transport R h2 (n + 1)
  setT hU n (n + 0) (esym (addn0 n)) Q).
Local Notation castB Q := (@current_degree_transport R h2 n setT hV
  d (d + 0) (esym (addn0 d)) Q).
Local Notation formX eta := (@current_constant_form R h2 (n + 1) setT hU n
  (@subgraph_mixed_covector R h2 d eta)).
Local Notation formB eta := (@current_constant_form R h2 n setT hV d eta).
Local Notation Q f eta := (@current_contraction R h2 (n + 1) n 0 setT hU
  (formX eta) (castX (S f))).
Local Notation Bc T eta := (@current_contraction R h2 n d 0 setT hV
  (formB eta) (castB (bd T))).
Local Notation repB j := (@is_integration_representable_current R h2 n
  j setT hV).
Local Notation repX j := (@is_integration_representable_current R h2
  (n + 1) j setT hU).
Local Notation varB j Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 n j setT hV Q hQ).
Local Notation varX j Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) j setT hU Q hQ).
Local Notation mB j Q hQ :=
  (@current_open_ambient_variation_measure R h2 n j setT hV Q hQ).
Local Notation rB j Q hQ := (@subgraph_base_variation_radon R h2 n j Q hQ).
Local Notation FB j Q hQ := (@radon_positive_compact_integral R EZ
  (varB j Q hQ) (mB j Q hQ) (rB j Q hQ)).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R EZ)).

(** Source for [subgraph_smoothing_boundary_approximation]: the smooth
    heights of Federer 4.5.9, p. 488, are locally Lipschitz and their
    subgraph boundaries converge on every compact test. *)
Local Lemma subgraph_smoothing_boundary_approximation (f : Z -> R) (T : CB n) :
  @subgraph_current_hypotheses R h2 n T f ->
  exists u : nat -> Z -> R,
    [ /\ (forall i, res (smooth T (e i)) (u i)), (forall i, lip (u i)) &
      @is_current_weak_sequence_limit R h2 (n + 1) n setT hU
        (fun i => S (u i)) (S f)].
Proof.
move=> hHyp; have [_ hRes _] := hHyp.
have [u hUSeq] := @subgraph_smoothing_sequence_exists R h2 n f T hRes.
have hTu i := let: And3 hTi _ _ := hUSeq i in hTi.
have hLip i := let: And3 _ hL _ := hUSeq i in hL.
have hM i := let: And3 _ _ hMi := hUSeq i in hMi.
exists u; split => //.
exact: (@subgraph_smoothed_boundary_weak_limit R h2 n f T u hHyp hM hTu).
Qed.

(** Source for [subgraph_smoothing_vertical_projected_bound]: the
    vertical upper inequality in Federer 4.5.9(10), p. 488. Its bound
    over every base set is the variation of the original base boundary. *)
Theorem subgraph_smoothing_vertical_projected_bound (f : Z -> R) (T : CB n) :
  @subgraph_current_hypotheses R h2 n T f ->
  exists (hB : repB d (bd T)) (hVf : repX d (V f)), forall B : set EZ,
    (measure_pushforward p (varX d (V f) hVf) B <= varB d (bd T) hB B)%E.
Proof.
move=> hHyp; have [_ _ hNormal] := hHyp.
have hB : repB d (bd T) := hNormal.2.
have [u [hRes hLip hWeak]] := subgraph_smoothing_boundary_approximation hHyp.
pose Ti := fun i => smooth T (e i).
have hBi i := @subgraph_smoothing_boundary_representable R h2 d T (e i)
  (@subgraph_smoothing_scale_positive R i).
have hProj i := @subgraph_graph_projected_vertical_variation R h2 d
  (u i) (hLip i) (Ti i) (hBi i) (hRes i).
pose hUi i := proj1_sig (cid (hProj i)).
have hDom i B : (measure_pushforward P (varX d (V (u i)) (hUi i)) B <=
    varB d (bd (Ti i)) (hBi i) B)%E.
  exact: (proj2_sig (cid (hProj i)) B).
have hWeakV := @subgraph_weak_smooth_contraction R h2 (n + 1)
  setT hU 1 d alpha (fun i => S (u i)) (S f) hWeak.
have hCon h (hH : Kplus h) eps : 0 < eps -> exists N : nat,
    forall i, (N <= i)%N -> `|FB d (bd (Ti i)) (hBi i) h -
      FB d (bd T) hB h| < eps.
  move=> heps.
  have [r [hr hR]] := @subgraph_smoothing_boundary_weak_variation
    R h2 d T hB h hH eps heps.
  have [N hN] := @subgraph_smoothing_scale_limit R r hr.
  exists N => i hi.
  exact: (hR (e i) (@subgraph_smoothing_scale_positive R i) (hN i hi) (hBi i)).
have hp : continuous P := @subgraph_projection_continuous R n.
have [hVf hVF] := @subgraph_projected_weak_limit_bound R h2 n d EZ P hp
  (varB d (bd T) hB) (mB d (bd T) hB) (rB d (bd T) hB)
  (fun i => V (u i)) (V f) hUi (fun i => varB d (bd (Ti i)) (hBi i))
  (fun i => mB d (bd (Ti i)) (hBi i)) (fun i => rB d (bd (Ti i)) (hBi i))
  hWeakV hDom hCon.
by exists hB, hVf.
Qed.

(** Source for [subgraph_smoothing_mixed_projected_bound]: the mixed
    upper inequality in Federer 4.5.9(10), p. 488. The comparison is
    between original scalar variations and permits any constant
    base covector in the mixed product. *)
Theorem subgraph_smoothing_mixed_projected_bound (f : Z -> R) (T : CB n)
    (eta : A_m Z R^o d) :
  @subgraph_current_hypotheses R h2 n T f ->
  exists (hB : repB 0 (Bc T eta)) (hQf : repX 0 (Q f eta)), forall B : set EZ,
    (measure_pushforward p (varX 0 (Q f eta) hQf) B <=
      varB 0 (Bc T eta) hB B)%E.
Proof.
move=> hHyp; have [_ _ hNormal] := hHyp.
have hWideB := @represented_current_degree_transport R h2 n setT hV d
  (d + 0) (esym (addn0 d)) (bd T) hNormal.2.
have hB := @current_contraction_represented R h2 n d 0 setT hV
  (formB eta) (castB (bd T)) hWideB.
have [u [hRes hLip hWeak]] := subgraph_smoothing_boundary_approximation hHyp.
pose Ti := fun i => smooth T (e i).
have hProj i := @subgraph_mixed_variation_projection R h2 d (u i)
  (hLip i) (Ti i) eta (hRes i).
pose hBi i := proj1_sig (cid (hProj i)).
pose hUi i := proj1_sig (cid (proj2_sig (cid (hProj i)))).
have hDom i B : (measure_pushforward P (varX 0 (Q (u i) eta) (hUi i)) B <=
    varB 0 (Bc (Ti i) eta) (hBi i) B)%E.
  exact: (proj2_sig (cid (proj2_sig (cid (hProj i)))) B).
have hWide := @subgraph_weak_degree_transport R h2 (n + 1) setT hU n (n + 0)
  (esym (addn0 n)) (fun i => S (u i)) (S f) hWeak.
have hWeakQ := @subgraph_weak_smooth_contraction R h2 (n + 1) setT hU n 0
  (formX eta) (fun i => castX (S (u i))) (castX (S f)) hWide.
have hCon h (hH : Kplus h) eps : 0 < eps -> exists N : nat,
    forall i, (N <= i)%N -> `|FB 0 (Bc (Ti i) eta) (hBi i) h -
      FB 0 (Bc T eta) hB h| < eps.
  move=> heps.
  have [r [hr hR]] := @subgraph_smoothed_boundary_contraction_weak_variation
    R h2 d T eta hB h hH eps heps.
  have [N hN] := @subgraph_smoothing_scale_limit R r hr.
  exists N => i hi.
  exact: (hR (e i) (@subgraph_smoothing_scale_positive R i) (hN i hi) (hBi i)).
have hp : continuous P := @subgraph_projection_continuous R n.
have [hQf hQF] := @subgraph_projected_weak_limit_bound R h2 n 0 EZ P hp
  (varB 0 (Bc T eta) hB) (mB 0 (Bc T eta) hB) (rB 0 (Bc T eta) hB)
  (fun i => Q (u i) eta) (Q f eta) hUi
  (fun i => varB 0 (Bc (Ti i) eta) (hBi i))
  (fun i => mB 0 (Bc (Ti i) eta) (hBi i))
  (fun i => rB 0 (Bc (Ti i) eta) (hBi i)) hWeakQ hDom hCon.
by exists hB, hQf.
Qed.

End SubgraphSmoothingBoundaryContractions.
