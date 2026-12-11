(** Federer (1969), 4.5.9, p. 488. The variation of the smoothed base
    current and its boundary converge on positive compact tests. The
    original smoothing of the boundary is the boundary of the
    original smoothing. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentDomainTransport
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentAmbientVariation
  SmoothingDilationSealed CurrentSmoothingOperators
  CurrentSmoothingRepresentable CurrentSmoothingWeakVariation
  CurrentSmoothingExteriorDerivative RadonMeasureUP RadonCompactScalarIntegral
  FunctionLatticeUP CompactSupportFunctionUP MeasureIntegralUniqueness
  NormalTopCoefficient SubgraphSmoothingEvenKernel SubgraphSmoothingFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphSmoothingBoundaryVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation X n := (R_n R n).
Local Notation NX n := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX n := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT n := (real_norm_metric_space (hNX n)).
Local Notation hin n := (@normal_top_base_interior R n).
Local Notation hFull n := (fun (x : X n) (_ : True) =>
  @norm_full_domain_interior R (X n) (NX n) x).
Local Notation C n h m := (@current_space R h2 n setT h m).
Local Notation rep n h m :=
  (@is_integration_representable_current R h2 n m setT h).
Local Notation rho n h m Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 n m setT h Q hQ).
Local Notation mRho n h m Q hQ :=
  (@current_open_ambient_variation_measure R h2 n m setT h Q hQ).
Local Notation bd n h m := (@current_boundary R h2 n m setT h).
Local Notation Phi n := (@subgraph_smoothing_even_kernel R n).
Local Notation hPhi n := (@subgraph_smoothing_even_kernel_laws R n).
Local Notation dil n := (@SmoothingDilation.value R n (Phi n)).
Local Notation hDil n := (@SmoothingDilation.laws R n (Phi n)).
Local Notation Smooth n m :=
  (@current_smoothing R h2 n m (Phi n) (dil n) (hPhi n) (hDil n)).
Local Notation hSmooth n m :=
  (@current_smoothing_representable R h2 n m
    (Phi n) (dil n) (hPhi n) (hDil n)).
Local Notation tr n m h h' :=
  (@current_domain_transport R h2 n setT h setT (erefl setT) h' m).
Local Notation smoothed n h m Q e :=
  (tr n m (hFull n) h (Smooth n m (tr n m h (hFull n) Q) e)).
Local Notation Kplus n :=
  (positive_function_lattice (@compactly_supported_continuous_functions R
    (XT n))).

(** Source for [subgraph_whole_variation_radon]: the ambient variation
    on the whole base space used in Federer 4.5.9, p. 488, is Radon
    by 2.2.17, p. 72, and 4.1.7, p. 358. Use the same Radon measure
    for either proof that the full space is open. *)
Local Lemma subgraph_whole_variation_radon n
    (h : forall x : X n, setT x -> norm_domain_interior (NX n) setT x)
    m (Q : C n h m) (hQ : rep n h m Q) :
  @is_radon_measure R (XT n) (rho n h m Q hQ).
Proof.
rewrite current_open_ambient_variation_actual.
have eH : h = hFull n by exact: Prop_irrelevance.
move: Q hQ; rewrite eH => Q hQ.
exact: (current_ambient_variation_laws hQ).2.
Qed.

(** Source for [subgraph_base_variation_radon]: on the original base
    of Federer 4.5.9, p. 488, the ambient variation in 4.1.7, p. 358,
    is Radon for every integration-representable current. *)
Definition subgraph_base_variation_radon n m (Q : C n (hin n) m)
    (hQ : rep n (hin n) m Q) :
  @is_radon_measure R (XT n) (rho n (hin n) m Q hQ) :=
  @subgraph_whole_variation_radon n (hin n) m Q hQ.

Local Notation F n h m Q hQ :=
  (@radon_positive_compact_integral R (XT n) (rho n h m Q hQ)
    (mRho n h m Q hQ) (@subgraph_whole_variation_radon n h m Q hQ)).

(** Source for [subgraph_whole_positive_compact_integrals_agree]:
    the positive compact test of the ambient variation in Federer
    4.5.9, p. 488, is the one used by the smoothing theorem in
    4.1.18, p. 375. The exact integral laws identify their values. *)
Local Lemma subgraph_whole_positive_compact_integrals_agree n m
    (Q : C n (hFull n) m) (hQ : rep n (hFull n) m Q) (f : XT n -> R) :
  Kplus n f -> F n (hFull n) m Q hQ f =
    @radon_positive_compact_integral R (XT n)
      (@current_ambient_variation R h2 n m Q hQ)
      (@current_ambient_variation_laws R h2 n m Q hQ).1
      (@current_ambient_variation_laws R h2 n m Q hQ).2 f.
Proof.
move=> hf.
have hF := @radon_positive_compact_integral_laws R (XT n)
  (rho n (hFull n) m Q hQ) (mRho n (hFull n) m Q hQ)
  (@subgraph_whole_variation_radon n (hFull n) m Q hQ) f hf.
have hA := @radon_positive_compact_integral_laws R (XT n)
  (@current_ambient_variation R h2 n m Q hQ)
  (@current_ambient_variation_laws R h2 n m Q hQ).1
  (@current_ambient_variation_laws R h2 n m Q hQ).2 f hf.
pose b := F n (hFull n) m Q hQ f.
fold b in hF.
rewrite current_open_ambient_variation_actual in hF.
exact: EFin_inj (measure_integral_unique hF hA).
Qed.

(** Source for [subgraph_smoothed_degree_representable]: the
    regularisation in Federer 4.5.9, p. 488, is representable in every
    degree by the smooth density of 4.1.18, p. 375. *)
Local Lemma subgraph_smoothed_degree_representable n m
    (h : forall x : X n, setT x -> norm_domain_interior (NX n) setT x)
    (Q : C n h m) (e : R) :
  0 < e -> rep n h m (smoothed n h m Q e).
Proof.
have hEq : h = hFull n by exact: Prop_irrelevance.
subst h.
rewrite !current_domain_transport_refl => he.
exact: (hSmooth n m Q e he).
Qed.

(** Source for [subgraph_smoothed_degree_weak_variation]: transport
    the weak convergence of variation in Federer 4.1.18, p. 375,
    to the ambient base space used in 4.5.9, p. 488. This comparison
    works for every representation witness at a positive scale. *)
Local Lemma subgraph_smoothed_degree_weak_variation n m
    (h : forall x : X n, setT x -> norm_domain_interior (NX n) setT x)
    (Q : C n h m) (hQ : rep n h m Q) (f : XT n -> R) :
  Kplus n f -> forall eps : R, 0 < eps -> exists r : R, 0 < r /\
    forall e : R, 0 < e -> e < r ->
    forall hQe : rep n h m (smoothed n h m Q e),
      `|F n h m (smoothed n h m Q e) hQe f - F n h m Q hQ f| < eps.
Proof.
have hEq : h = hFull n by exact: Prop_irrelevance.
subst h.
move=> hf eps hEps.
have [r [hr hLimit]] := @current_smoothing_weak_variation R h2 n m
  (Phi n) (dil n) (hPhi n) (hDil n) Q hQ f hf eps hEps.
exists r; split=> // e he her hQe.
have hTransfer (P : C n (hFull n) m) (hP : rep n (hFull n) m P) :
  P = Smooth n m Q e ->
  `|F n (hFull n) m P hP f - F n (hFull n) m Q hQ f| < eps.
  move=> eP; subst P.
  rewrite !subgraph_whole_positive_compact_integrals_agree //.
  have eRep : hP = hSmooth n m Q e he by exact: Prop_irrelevance.
  rewrite eRep; exact: hLimit e he her.
apply: (hTransfer _ hQe).
by rewrite !current_domain_transport_refl.
Qed.

Local Notation Fb n m Q hQ :=
  (@radon_positive_compact_integral R (XT n) (rho n (hin n) m Q hQ)
    (mRho n (hin n) m Q hQ) (@subgraph_base_variation_radon n m Q hQ)).

(** Source for [subgraph_smoothing_current_representable]: the base
    top current T_e of Federer 4.5.9, p. 488, has the original
    integration representation of 4.1.18, p. 375. *)
Lemma subgraph_smoothing_current_representable n (T : C n (hin n) n) e :
  0 < e -> rep n (hin n) n (@subgraph_smoothed_current R h2 n T e).
Proof. exact: subgraph_smoothed_degree_representable. Qed.

(** Source for [subgraph_smoothing_current_weak_variation]: the
    top-current variation comparison in Federer 4.5.9, p. 488,
    uses the positive compact test convergence of 4.1.18, p. 375. *)
Lemma subgraph_smoothing_current_weak_variation n (T : C n (hin n) n)
    (hT : rep n (hin n) n T) (f : XT n -> R) :
  Kplus n f -> forall eps : R, 0 < eps -> exists r : R, 0 < r /\
    forall e : R, 0 < e -> e < r ->
    forall hTe : rep n (hin n) n (@subgraph_smoothed_current R h2 n T e),
      `|Fb n n (@subgraph_smoothed_current R h2 n T e) hTe f -
        Fb n n T hT f| < eps.
Proof. exact: subgraph_smoothed_degree_weak_variation. Qed.

Section SubgraphBoundary.
Variable d : nat.
Local Notation n := d.+1.
Local Notation h := (hin n).
Local Notation B := (bd n h d).
Local Notation smooth := (@subgraph_smoothed_current R h2 n).

(** Source for [subgraph_smoothed_boundary_commutation]: the
    regularised boundary is the boundary of the regularisation in
    Federer 4.5.9, p. 488, using the commutation law of 4.1.18,
    p. 375, on the full base domain. *)
Local Lemma subgraph_smoothed_boundary_commutation
    (hI : forall x : X n, setT x -> norm_domain_interior (NX n) setT x)
    (T : C n hI n) e :
  0 < e -> bd n hI d (smoothed n hI n T e) =
    smoothed n hI d (bd n hI d T) e.
Proof.
have eH : hI = hFull n by exact: Prop_irrelevance.
subst hI.
rewrite !current_domain_transport_refl => he.
exact: current_smoothing_boundary_commutation he T.
Qed.

(** Source for [subgraph_smoothing_boundary_representable]: the
    boundary of T_e in Federer 4.5.9, p. 488, is representable by
    commutation with smoothing and its smooth density in 4.1.18. *)
Lemma subgraph_smoothing_boundary_representable (T : C n h n) e :
  0 < e -> rep n h d (B (smooth T e)).
Proof.
move=> he; rewrite /subgraph_smoothed_current
  (@subgraph_smoothed_boundary_commutation h T e he).
exact: subgraph_smoothed_degree_representable.
Qed.

(** Source for [subgraph_smoothing_boundary_weak_variation]: the
    ambient variation of the smoothed boundary tends to that of
    the original boundary on every positive compact test in Federer
    4.5.9, p. 488, by the boundary commutation and weak variation
    theorems of 4.1.18, p. 375. *)
Lemma subgraph_smoothing_boundary_weak_variation (T : C n h n)
    (hB : rep n h d (B T)) (f : XT n -> R) :
  Kplus n f -> forall eps : R, 0 < eps -> exists r : R, 0 < r /\
    forall e : R, 0 < e -> e < r ->
    forall hBe : rep n h d (B (smooth T e)),
      `|Fb n d (B (smooth T e)) hBe f - Fb n d (B T) hB f| < eps.
Proof.
move=> hf eps hEps.
have [r [hr hLimit]] := @subgraph_smoothed_degree_weak_variation n d h
  (B T) hB f hf eps hEps.
exists r; split=> // e he her hBe.
have hTransfer (P : C n h d) (hP : rep n h d P) :
  P = smoothed n h d (B T) e ->
  `|Fb n d P hP f - Fb n d (B T) hB f| < eps.
  move=> eP; subst P; exact: hLimit e he her hP.
apply: (hTransfer _ hBe).
exact: subgraph_smoothed_boundary_commutation.
Qed.

End SubgraphBoundary.
End SubgraphSmoothingBoundaryVariation.
