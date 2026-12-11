(** Federer (1969), 4.5.9, p. 488. On a compact base, the volume of
    the symmetric difference of the original and regularised subgraphs
    is bounded by the local mass estimate for the difference of the
    corresponding top currents. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws HilbertFormCompactness CurrentSpaces
  CurrentIntegrationCriterion CurrentDomainTransport
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentSmoothingOperators CurrentSmoothingZeroDimension
  CurrentMassSealed CurrentMassFiniteAlgebra NormalCurrentsUP
  EuclideanClosedSupportTubeNorm
  MeasureBasic TopologicalBorel MeasurableFunctionUP SummableRealFunctionUP
  EuclideanLebesgueDimensions NormalTopCoefficient NormalTopSlab
  SmoothingDilationSealed SubgraphCurrentHead SubgraphCurrentStatement
  SubgraphSmoothingEvenKernel SubgraphSmoothingFunction
  SubgraphSmoothingMassLimit SubgraphDifferenceBaseMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphSmoothingVolumeLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X d := (R_n R d).
Local Notation hInn d := (@euclidean_inner_productP R d).
Local Notation NX d := (inner_norm (hInn d)).
Local Notation hNX d := (inner_norm_real_norm (hInn d)).
Local Notation IZ := (inner_metric_space (hInn n)).
Local Notation NZ := (real_norm_metric_space (hNX n)).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (NX d) x).
Local Notation hBase := (@normal_top_base_interior R n).
Local Notation C d h := (@current_space R h2 d setT h d).
Local Notation rep d h T :=
  (@is_integration_representable_current R h2 d d setT h T).
Local Notation ambient d h T hT :=
  (@CurrentOpenAmbientVariation.value R h2 d d setT h T hT).
Local Notation normal h T := (@is_locally_normal_current R h2 n setT h n T).
Local Notation transport d h h' := (@current_domain_transport R h2 d setT h
  setT (erefl setT) h' d).
Local Notation Phi d := (@subgraph_smoothing_even_kernel R d).
Local Notation hPhi d := (@subgraph_smoothing_even_kernel_laws R d).
Local Notation dil d := (@SmoothingDilation.value R d (Phi d)).
Local Notation hDil d := (@SmoothingDilation.laws R d (Phi d)).
Local Notation Smooth d := (@current_smoothing R h2 d d
  (Phi d) (dil d) (hPhi d) (hDil d)).
Local Notation Smoothed d h T e := (transport d (hFull d) h
  (Smooth d (transport d h (hFull d) T) e)).

(** Source for [subgraph_smoothing_transported_compact_bound]: the
    local variation estimate of Federer 4.5.9, p. 488, on the whole
    space used in the theorem statement. Equal domain presentations
    agree by 4.1.11, p. 366. Ambient dimension zero uses the smoothing
    identity of 4.1.18, p. 374. Supporting lemma. *)
Lemma subgraph_smoothing_transported_compact_bound
    (h : forall x : X n, setT x -> norm_domain_interior (NX n) setT x)
    (T : C n h) (B : set NZ) :
  normal h T -> compact B -> exists c : R, 0 <= c /\
    forall e, 0 < e -> e < 1 -> forall hQ : rep n h (Smoothed n h T e - T),
      (ambient n h (Smoothed n h T e - T) hQ B <= (e * c)%:E)%E.
Proof.
move=> hT hB.
have eH : h = hFull n := Prop_irrelevance _ _.
subst h.
case: n T B hT hB => [|m] T B hT hB.
- exists 0; split; first exact: lexx.
  move=> e he _ hQ.
  have hZero : Smoothed 0%N (hFull 0%N) T e - T = 0.
    rewrite !current_domain_transport_refl.
    by rewrite (@current_smoothing_zero_dimension R h2 0%N
      (Phi 0%N) (dil 0%N) (hPhi 0%N) (hDil 0%N) e he T) subrr.
  pose Q := Smoothed 0%N (hFull 0%N) T e - T.
  have hm := @current_open_ambient_variation_measure R h2 0%N 0%N
    setT (hFull 0%N) Q hQ.
  have hUpper : (ambient 0%N (hFull 0%N) Q hQ B <=
      ambient 0%N (hFull 0%N) Q hQ setT)%E.
    exact: (measure_mono hm (fun _ _ => Logic.I)).
  have hAll := @current_open_ambient_variation_total R h2 0%N 0%N
    setT (hFull 0%N) Q hQ.
  have hMassZero : @CurrentMass.value R h2 0%N 0%N setT (hFull 0%N) Q = 0%E.
    by rewrite /Q hZero current_mass_zero.
  rewrite hMassZero in hAll.
  by rewrite mulr0; apply: le_trans hUpper _; rewrite hAll.
- have [c [hc hMass]] := @subgraph_smoothing_top_compact_mass_bound
    R h2 m.+1 m (Phi m.+1) (dil m.+1) (hPhi m.+1) (hDil m.+1)
    T (erefl _) hT.2 B hB.
  exists c; split=> // e he he1 hQ.
  have hTransport (Q : C m.+1 (hFull m.+1)) (hRep : rep m.+1 (hFull m.+1) Q) :
      Q = Smooth m.+1 T e - T ->
      (ambient m.+1 (hFull m.+1) Q hRep B <= (e * c)%:E)%E.
    move=> hQeq; subst Q.
    rewrite (@current_open_ambient_variation_actual R h2 m.+1 m.+1
      setT (hFull m.+1) _ hRep).
    exact: (hMass e he he1 hRep).
  apply: (hTransport _ hQ).
  by rewrite !current_domain_transport_refl.
Qed.

Local Notation smooth := (@subgraph_smoothed_current R h2 n).
Local Notation res := (@subgraph_current_restriction R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation LebX := (@euclidean_lebesgue_measure R (n + 1)).
Local Notation p := (@normal_top_projection R n).
Local Notation G := (@subgraph_current_region R n).
Local Notation measurable f :=
  (is_measure_measurable_function Leb (real_total_integrand f)).

(** Source for [subgraph_smoothing_compact_volume_bound]: the original
    convergence of the local symmetric-difference volume in Federer
    4.5.9, p. 488, expressed by its uniform bound e times a finite
    constant for all positive e below one. Direct formalisation. *)
Theorem subgraph_smoothing_compact_volume_bound
    (f : X n -> R) (T : C n hBase) (B : set IZ) :
  measurable f -> res T f -> normal hBase T -> compact B ->
  exists c : R, 0 <= c /\ forall (e : R) (k : X n -> R),
    0 < e -> e < 1 -> measurable k -> res (smooth T e) k ->
    (LebX (((G f `\` G k) `|` (G k `\` G f)) `&` (p @^-1` B))
      <= (e * c)%:E)%E.
Proof.
move=> hf hRes hNorm hB.
have hBN := (inner_norm_compact_topology_iff (hInn n) B).1 hB.
have hBorel := closed_borel_set (compact_closed (@metric_hausdorff R IZ) hB).
have [c [hc hMass]] := @subgraph_smoothing_transported_compact_bound
  hBase T B hNorm hBN.
exists c; split=> // e k he he1 hk hK.
have [hQ hVol] := @subgraph_difference_base_mass R h2 n f k T (smooth T e)
  hf hk hRes hK.
rewrite -(hVol B hBorel).
exact: (hMass e he he1 hQ).
Qed.

End SubgraphSmoothingVolumeLimit.
