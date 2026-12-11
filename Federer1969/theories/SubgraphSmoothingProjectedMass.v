(** Federer (1969), 4.5.9 (11), p. 488. Pass the projected variation
    estimates of the smooth graph currents to the weak limit, using
    the positive compact test integrals of the base boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness CurrentSpaces CurrentDomain CurrentBoundary
  CurrentCoefficientNorms CurrentIntegrationCriterion CurrentWeakSequenceLimit
  CurrentAmbientVariation CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws EuclideanFullDomainMeasure
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  EuclideanRadonNormPresentation LipschitzUP MeasureUP MeasureBinaryAddition
  MeasurePushforward RadonMeasureUP RadonCompactScalarIntegral
  CompactSupportFunctionUP FunctionLatticeUP NormalTopSlab NormalTopSlabForm
  NormalTopCoefficient SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphMassLocal SubgraphGraphSupport SubgraphProjectedMassBound
  SubgraphProjectedTestBound SubgraphWeakProjectedVariation
  SubgraphRadonMeasureSum SubgraphSmoothingBoundaryVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphSmoothingProjectedMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation EX := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1)))).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 n setT hV m).
Local Notation D := (@current_test_space R h2 (n + 1) setT hU n).
Local Notation tv := (@current_test_value R h2 (n + 1) setT hU n).
Local Notation cv := (@current_value R h2 (n + 1) setT hU n).
Local Notation AN := (@current_form_comass R h2 (n + 1) n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation p := (@normal_top_projection R n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation hLebR := (euclidean_radon_norm_presentation hLeb
  (@euclidean_lebesgue_radon R n)).
Local Notation repS :=
  (@is_integration_representable_current R h2 (n + 1) n setT hU).
Local Notation repB m := (@is_integration_representable_current R h2 n m setT
  hV).
Local Notation varS Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) n setT hU Q hQ).
Local Notation varB m Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 n m setT hV Q hQ).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R EZ)).

Local Notation mb m Q hQ :=
  (@current_open_ambient_variation_measure R h2 n m setT hV Q hQ).
Local Notation rb m Q hQ := (@subgraph_base_variation_radon R h2 n m Q hQ).
Local Notation Fb Q hQ := (@radon_positive_compact_integral R EZ
  (varB d Q hQ) (mb d Q hQ) (rb d Q hQ)).
(** Source for [subgraph_base_variation_sum]: the limiting measure
    in the projected bound of Federer 4.5.9 (11), p. 488. *)
Local Definition subgraph_base_variation_sum (Q : C d) (hQ : repB d Q)
    (B : set EZ) := (Leb B + varB d Q hQ B)%E.
Local Notation Sum Q hQ := (@subgraph_base_variation_sum Q hQ).
Local Notation mSum Q hQ := (@measure_binary_addition_is_measure R EZ
  Leb (varB d Q hQ) hLeb (mb d Q hQ)).
Local Notation rSum Q hQ := (@radon_measure_binary_addition R EZ
  Leb (varB d Q hQ) hLeb (mb d Q hQ) hLebR (rb d Q hQ)).
Local Notation Fsum Q hQ := (@radon_positive_compact_integral R EZ
  (Sum Q hQ) (mSum Q hQ) (rSum Q hQ)).

(** Source for [subgraph_projected_mass_weak_limit]: the measure
    comparison in Federer 4.5.9 (11), p. 488. Approximate S weakly by
    Lipschitz graph currents whose base-boundary variations converge
    on positive compact tests. The proof uses the true graph bound
    from pp. 486–487 and the original variation of the weak limit. *)
Lemma subgraph_projected_mass_weak_limit (f : Z -> R) (u : nat -> Z -> R)
    (T : C n) (Ti : nat -> C n)
    (hB : repB d (bd T)) (hBi : forall i, repB d (bd (Ti i))) :
  (forall i, @is_locally_metric_lipschitz R EZ (real_norm_metric_space hNA)
    setT (u i)) ->
  (forall i, @subgraph_current_restriction R h2 n (Ti i) (u i)) ->
  @is_current_weak_sequence_limit R h2 (n + 1) n setT hU
    (fun i => S (u i)) (S f) ->
  (forall h, Kplus h -> forall eps : R, 0 < eps -> exists N : nat,
    forall i, (N <= i)%N -> `|Fb (bd (Ti i)) (hBi i) h - Fb (bd T) hB h| <
      eps) ->
  exists hS : repS (S f), forall B : set EZ,
    (measure_pushforward p (varS (S f) hS) B <= Sum (bd T) hB B)%E.
Proof.
move=> hLip hRes hWeak hCon.
pose P := fun y : EX => (p y : EZ).
have hP : continuous P := @subgraph_projection_continuous R n.
have hSi i := @subgraph_graph_variation_representable R h2 n (u i) (hLip i).
have hBounds h (hH : Kplus h) : exists b : nat -> R,
    (forall eps : R, 0 < eps -> exists N : nat, forall i, (N <= i)%N ->
      `|b i - Fsum (bd T) hB h| < eps) /\
    (forall i (phi : D), (forall y : UT, AN (tv phi (set_val y)) <=
      h (P (set_val y))) -> cv (S (u i)) phi <= b i).
  exists (fun i => Fsum (bd (Ti i)) (hBi i) h); split.
    move=> eps hEps.
    have [N hN] := hCon h hH eps hEps.
    exists N => i hi.
    have eS (Q : C d) (hQ : repB d Q) : Fsum Q hQ h =
        @radon_positive_compact_integral R EZ Leb hLeb hLebR h + Fb Q hQ h.
      exact: (@radon_positive_compact_integral_binary_addition R EZ
        Leb (varB d Q hQ) hLeb (mb d Q hQ) hLebR (rb d Q hQ)
        (mSum Q hQ) (rSum Q hQ) h hH).
    rewrite !eS.
    by rewrite opprD addrACA subrr add0r; exact: hN.
  move=> i phi hPhi.
  apply: (@subgraph_projected_variation_test_bound R h2 n n EZ P hP
    (Sum (bd (Ti i)) (hBi i)) (mSum (bd (Ti i)) (hBi i))
    (rSum (bd (Ti i)) (hBi i)) (S (u i)) (hSi i) _ h hH phi).
    exact: (@subgraph_graph_projected_variation_bound R h2 d (u i) (hLip i)
      (Ti i) (hSi i) (hBi i) (hRes i)).
  move=> x; exact: hPhi (@euclidean_full_domain_point R (n + 1) x).
have hS := @subgraph_weak_projected_representable R h2 (n + 1) n setT hU
  EZ P hP (Sum (bd T) hB) (mSum (bd T) hB) (rSum (bd T) hB)
  (fun i => S (u i)) (S f) hWeak hBounds.
exists hS => B.
exact: (@subgraph_weak_projected_variation R h2 (n + 1) n setT hU EZ P hP
  (Sum (bd T) hB) (mSum (bd T) hB) (rSum (bd T) hB)
  (fun i => S (u i)) (S f) hWeak hBounds hS B).
Qed.

End SubgraphSmoothingProjectedMass.
