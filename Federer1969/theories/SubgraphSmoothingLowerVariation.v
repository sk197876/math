(** Federer (1969), 4.5.9 (8) and (9), p. 488. The two lower
    projected variation bounds survive regularisation. The reverse
    bounds follow from the corresponding signed identities in (6). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces CurrentIntegrationCriterion CurrentConstantFields
  CurrentContraction CurrentDegreeTransport CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws EuclideanLebesgueDimensions
  EuclideanLebesgueCompactInner EuclideanRadonNormPresentation
  MeasurePushforward RadonCompactScalarIntegral NormalCurrentsUP
  CompactSupportFunctionUP FunctionLatticeUP
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopCoefficient
  NormalTopStatement SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphGraphSupport SubgraphLowerVariation SubgraphSmoothingFunction
  SubgraphSmoothingSequence SubgraphSmoothingWeakBoundary
  SubgraphSmoothingBoundaryVariation SubgraphWeakContractions
  SubgraphProjectedTestBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphSmoothingLowerVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation EX := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1)))).
Local Notation CT := (@current_space R h2 n setT hV n).
Local Notation CX m := (@current_space R h2 (n + 1) setT hU m).
Local Notation p := (@normal_top_projection R n).
Local Notation P := (fun x : EX => (p x : EZ)).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation hLebR := (euclidean_radon_norm_presentation hLeb
  (@euclidean_lebesgue_radon R n)).
Local Notation e := (@subgraph_smoothing_scale R).
Local Notation smooth := (@subgraph_smoothed_current R h2 n).
Local Notation cast Q := (@current_degree_transport R h2 (n + 1) setT hU
  n (n + 0) (esym (addn0 n)) Q).
Local Notation base_form := (@current_constant_form R h2 (n + 1) setT hU n
  (@normal_top_lower_covector R h2 n)).
Local Notation contract a Q := (@current_contraction R h2 (n + 1) n 0
  setT hU a (cast Q)).
Local Notation Q0 f := (contract base_form (S f)).
Local Notation Qh f := (@normal_top_lower_current R h2 n (S f)).
Local Notation repT := (@is_integration_representable_current R h2 n n setT hV).
Local Notation repQ :=
  (@is_integration_representable_current R h2 (n + 1) 0 setT hU).
Local Notation varT T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n n setT hV T hT).
Local Notation varQ Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) 0 setT hU Q hQ).
Local Notation mT T hT :=
  (@current_open_ambient_variation_measure R h2 n n setT hV T hT).
Local Notation rT T hT := (@subgraph_base_variation_radon R h2 n n T hT).
Local Notation FT T hT := (@radon_positive_compact_integral R EZ
  (varT T hT) (mT T hT) (rT T hT)).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R EZ)).

(** Source for [subgraph_smoothing_lower_projected_bounds]: the upper
    bounds for the two lower-coordinate contractions in Federer
    4.5.9, p. 488, used in (8) and (9). The convergence uses the
    original compact positive tests of the ambient variations. *)
Theorem subgraph_smoothing_lower_projected_bounds (f : Z -> R) (T : CT)
    (hT : repT T) :
  @subgraph_current_hypotheses R h2 n T f ->
  exists (h0 : repQ (Q0 f)) (hH : repQ (Qh f)), forall B : set EZ,
    (measure_pushforward p (varQ (Q0 f) h0) B <= Leb B)%E /\
    (measure_pushforward p (varQ (Qh f) hH) B <= varT T hT B)%E.
Proof.
move=> hHyp; have [_ hRes _] := hHyp.
have [u hUSeq] := @subgraph_smoothing_sequence_exists R h2 n f T hRes.
pose Ti := fun i => smooth T (e i).
have hWL := @subgraph_smoothed_boundary_weak_limit R h2 n f T u hHyp
  (fun i => let: And3 _ _ hM := hUSeq i in hM)
  (fun i => let: And3 hTi _ _ := hUSeq i in hTi).
have hWide := @subgraph_weak_degree_transport R h2 (n + 1) setT hU n (n+0)
  (esym (addn0 n)) (fun i => S (u i)) (S f) hWL.
have hW0 := @subgraph_weak_smooth_contraction R h2 (n + 1) setT hU n 0
  base_form (fun i => cast (S (u i))) (cast (S f)) hWide.
have hWH := @subgraph_weak_smooth_contraction R h2 (n + 1) setT hU n 0
  (@normal_top_lower_form R h2 n) (fun i => cast (S (u i))) (cast (S f)) hWide.
have hp : continuous P := @subgraph_projection_continuous R n.
have hEq0 i := @subgraph_graph_projected_base_contraction_variation R h2 n
  (u i) (let: And3 _ hL _ := hUSeq i in hL).
pose h0i i := proj1_sig (cid (hEq0 i)).
have hd0 i B : (measure_pushforward P (varQ (Q0 (u i)) (h0i i)) B <= Leb B)%E.
  have hx := proj2_sig (cid (hEq0 i)).
  by rewrite hx.
have hC0 h (hGood : Kplus h) (eps : R) : 0 < eps -> exists N : nat,
    forall i, (N <= i)%N -> `|@radon_positive_compact_integral R EZ Leb
      hLeb hLebR h - @radon_positive_compact_integral R EZ Leb hLeb hLebR h|
      < eps.
  by move=> he; exists 0%N => i _; rewrite subrr normr0.
have [h0 h0B] := @subgraph_projected_weak_limit_bound R h2 n 0 EZ P hp
  Leb hLeb hLebR (fun i => Q0 (u i)) (Q0 f) h0i (fun _ => Leb)
  (fun _ => hLeb) (fun _ => hLebR) hW0 hd0 hC0.
have hEqH i := @subgraph_graph_projected_height_contraction_variation R h2 n
  (u i) (let: And3 _ hL _ := hUSeq i in hL) (Ti i)
  (let: And3 hTi _ _ := hUSeq i in hTi).
pose hHi i := proj1_sig (cid (hEqH i)).
pose hTi i := proj1_sig (cid (proj2_sig (cid (hEqH i)))).
have hdH i B :
    (measure_pushforward P (varQ (Qh (u i)) (hHi i)) B <= varT (Ti i) (hTi i)
  B)%E.
  have hx := proj2_sig (cid (proj2_sig (cid (hEqH i)))).
  by rewrite hx.
have hCH h (hGood : Kplus h) (eps : R) : 0 < eps -> exists N : nat,
    forall i, (N <= i)%N -> `|FT (Ti i) (hTi i) h - FT T hT h| < eps.
  move=> heps.
  have [r [hr hR]] := @subgraph_smoothing_current_weak_variation
    R h2 n T hT h hGood eps heps.
  have [N hN] := @subgraph_smoothing_scale_limit R r hr.
  exists N => i hi.
  exact: (hR (e i) (@subgraph_smoothing_scale_positive R i) (hN i hi) (hTi i)).
have [hH hHB] := @subgraph_projected_weak_limit_bound R h2 n 0 EZ P hp
  (varT T hT) (mT T hT) (rT T hT) (fun i => Qh (u i)) (Qh f) hHi
  (fun i => varT (Ti i) (hTi i)) (fun i => mT (Ti i) (hTi i))
  (fun i => rT (Ti i) (hTi i)) hWH hdH hCH.
exists h0, hH => B; split; [exact: h0B|exact: hHB].
Qed.

End SubgraphSmoothingLowerVariation.
