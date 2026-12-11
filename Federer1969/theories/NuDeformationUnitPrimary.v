(** Federer (1969), 4.2.26, p. 431. Joint Cauchy
    assertions for the ordinary primary cubical operators. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentIntegrationCriterion CurrentMassSealed
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentAlgebra
  RectifiableCurrentFiniteSums
  CubicalRetraction CubicalRetractionIntegralWeight CubicalRetractionSymmetry
  EuclideanClosedSupportTube PartialFunctionUP PartialFunctionBasic
  MeasureSubsetIntegral
  DeformationTheoremWeight DeformationTheoremAdmissible
  DeformationTheoremTranslation
  AdmissibleDeformationUP FlatChainsModNuSize FlatChainsModNuMassApprox
  NuDeformationCutoffIntegral NuDeformationCutoffCauchy NuDeformationLimitFlat
  NuDeformationLimitApproximation NuDeformationCompactImages
  NuDeformationCompactContinuity
  NuDeformationCubicalTail NuDeformationUnitImages
  DeformationTheoremDecomposition NuDeformationLimitAlgebra
  NuDeformationUnitConvergence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitPrimary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Variables nu p : nat.
Hypothesis hp : (p <= n)%N.
Variable a : E.
Hypothesis ha : @cubical_unit_cube R n a.
Variables K CC L : Index.
Hypothesis hKC : forall x, car K x -> Int (car CC) x.
Local Notation tube A := (@euclidean_closed_support_tube R n A (2 * n%:R)).
Hypothesis hL : forall x, tube (car CC) x -> Int (car L) x.
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation intIn J m := (@is_integral_current_supported_in R h2 n Full
  hFull m J).
Local Notation rectIn J m :=
  (@is_rectifiable_current_supported_in R h2 n m Full hFull J).
Local Notation Fnu J m := (@nu_flat_size R h2 n Full hFull J nu m).
Local Notation Cauchy J m := (@nu_deformation_cauchy R h2 n Full hFull nu J m).
Local Notation v := (@deformation_weight R n p a).
Local Notation u x := (@cubical_retraction_weight R n p (x + a)).
Local Notation hv := (@deformation_weight_admissible R n p a).
Local Notation push := (@deformation_push R h2 n p p a p).
Local Notation step i := (@deformation_step R h2 n p i a p).
Local Notation chain := (@deformation_chain R h2 n p a p).
Local Notation wf := (partial_function_total
  (fun x : E => @cubical_weight_power R n p (a + x))).
Local Notation B r := ([set x : E | 0 < v x /\ ~ (r < v x)]).

Variable Y : nat -> C p.
Hypothesis hY : forall k, intIn K p (Y k).
Hypothesis hYsum : exists b : R, forall N,
  (\sum_(k<N) Fnu K p (Y k.+1 - Y k) <= b%:E)%E.
Hypothesis hAdm : forall k, @is_admissible_current R h2 n v p (Y k).
Local Notation hRep k := (integral_current_normal_supported (hY k)).1.1.1.
Local Notation rho k := (@deformation_variation R h2 n p (Y k) (hRep k)).
Local Notation reduced k r :=
  (@nu_deformation_superlevel_cut R h2 n v hv p (Y k) (hRep k) r).
Variable phi : nat -> nat.
Hypothesis hPhi : forall k, (k <= phi k)%N.
Hypothesis hTail : forall e : R, 0 < e -> exists delta : R, 0 < delta /\
  exists N, forall k, (N <= k)%N -> forall A : set E,
    (forall x, A x -> @cubical_retraction_weight R n p (a + x) <= delta) ->
    (measure_subset_upper_integral (rho (phi k)) A wf <= e%:E)%E.

(** Source for [nu_deformation_unit_primary_cauchy]:
    the two primary cubical operators and the sum of steps
    in the construction of 4.2.9, p. 407, have flat limits
    modulo nu in the deformation of Federer 4.2.26, p. 431. *)
Lemma nu_deformation_unit_primary_cauchy :
  [ /\ Cauchy L p (fun k => push (Y (phi k))),
    Cauchy L p.+1 (fun k => step p (Y (phi k))) &
    Cauchy L p.+1 (fun k => chain (Y (phi k))) ].
Proof.
have hAt i (hpi : (p <= i)%N) (hi : (i <= n)%N) :=
  @nu_deformation_unit_cut_cauchy R h2 n hn nu p i hp hpi hi
    a ha K CC L hKC hL Y hY hYsum hAdm phi hPhi hTail.
have [hPush hStep] := hAt p (leqnn p) hp.
split=> //.
rewrite /deformation_chain.
apply: (@nu_deformation_cauchy_finite_sum R h2 n Full hFull L nu
  p.+1 (index_iota p n.+1) (fun i k => step i (Y (phi k)))).
move=> i; rewrite mem_index_iota ltnS=> /andP [hpi hi].
exact: (hAt i hpi hi).2.
Qed.
End NuDeformationUnitPrimary.
