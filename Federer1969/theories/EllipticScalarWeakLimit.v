(** Federer (1969), 5.2.2, p. 533. A scalar distributional
    limit with uniform Hölder and square-integral bounds
    on the differentials is of class one. The functions
    and their differentials converge uniformly on compact
    sets. The proof uses the bound gamma squared from
    Federer's erratum for the integral in the proof. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals
  constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP NormDifferentialLocal NormRegularity
  RealMetricBackground MeasureRestriction PartialFunctionBasic Distributions
  EllipticL2 HolderConstant EllipticScalarGradient
  EllipticDistributionLimitUP EllipticScalarFamilyModulus EllipticScalarLimitExtraction
  EllipticScalarDensityLimit EllipticScalarDistributionUnique EllipticSubsequenceCriterion
  MeasureConvergenceSubsequenceLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarWeakLimit.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation HX := (@euclidean_inner_productP R m).
Local Notation XT := (inner_metric_space HX).
Local Notation HT := (inner_metric_space (@elliptic_scalar_gradient_productP R m)).
Local Notation NX := (inner_norm HX).
Local Notation GX := (inner_norm_real_norm HX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation S := (real_line_metric R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DD := (@distribution_space R X R^o _ _ GX GS U hU).
Local Notation nu := (measure_restrict mu U).
Local Notation grad g := (fun x : XT => (elliptic_scalar_gradient U g x : HT)).

(** Source for [elliptic_distribution_limit_subsequence]:
    supporting the final subsequence argument in Federer 5.2.2,
    p. 533. All test integrals converge to the same evaluation
    along each strict subsequence. *)
Lemma elliptic_distribution_limit_subsequence (T : DD) (f : nat -> XT -> S)
    (s : nat -> nat) :
  (forall i, (s i < s i.+1)%N) ->
  @is_elliptic_scalar_distribution_limit R m U hU T f ->
  @is_elliptic_scalar_distribution_limit R m U hU T (fun i => f (s i)).
Proof.
move=> hs hT phi; have [a [hA hCvg]] := hT phi.
exists (fun i => a (s i)); split; first by move=> i; apply: hA.
exact: (@strict_subsequence_topological_limit S a _ s hs hCvg).
Qed.

(** Source for [federer_5_2_2]: Federer 5.2.2, p. 533.
    If the approximating class-one functions converge against
    every test and their derivatives have common finite Hölder
    and square-norm bounds, the distribution is represented
    by a class-one function with the original two bounds. The
    full sequence and its differentials converge on every
    compact subset of U. *)
Theorem federer_5_2_2 (T : DD) (f : nat -> XT -> S) (delta beta gamma : R) :
  0 < delta -> delta <= 1 ->
  (forall i, norm_class GX GS U (f i) 1%N) ->
  (forall i, @is_holder_bound R XT HT U (grad (f i)) delta beta) ->
  (forall i, (elliptic_l2_norm nu (partial_function_total (grad (f i))) <= gamma%:E)%E) ->
  @is_elliptic_scalar_distribution_limit R m U hU T f ->
  exists g : XT -> S,
    norm_class GX GS U g 1%N /\
    @is_elliptic_scalar_distribution_density R m U hU T g /\
    @is_holder_bound R XT HT U (grad g) delta beta /\
    (elliptic_l2_norm nu (partial_function_total (grad g)) <= gamma%:E)%E /\
    elliptic_compact_uniform_limit_on U f g /\
    elliptic_compact_uniform_limit_on U (fun i => grad (f i)) (grad g).
Proof.
move=> hd hd1 hF hHolder hNorm hT.
have hAny (s : nat -> nat) (hs : forall i, (s i < s i.+1)%N) :
    exists (t : nat -> nat) (g : XT -> S),
      (forall i, (t i < t i.+1)%N) /\ norm_class GX GS U g 1%N /\
      @is_elliptic_scalar_distribution_density R m U hU T g /\
      @is_holder_bound R XT HT U (grad g) delta beta /\
      (elliptic_l2_norm nu (partial_function_total (grad g)) <= gamma%:E)%E /\
      elliptic_compact_uniform_limit_on U (fun i => f (s (t i))) g /\
      elliptic_compact_uniform_limit_on U (fun i => grad (f (s (t i)))) (grad g).
  have hSubT := @elliptic_distribution_limit_subsequence T f s hs hT.
  have [t [q [ht [hQ [hB [hN [hUL hDL]]]]]]] :=
    @elliptic_scalar_limit_extraction R m U hU T (fun i => f (s i)) delta beta gamma
      hd hd1 (fun i => hF (s i)) (fun i => hHolder (s i)) (fun i => hNorm (s i)) hSubT.
  have hSubT' := @elliptic_distribution_limit_subsequence T (fun i => f (s i)) t ht hSubT.
  have hDensity := @elliptic_scalar_distribution_density_of_limit R m U hU
    T (fun i => f (s (t i))) q hQ hSubT' hUL.
  exists t,q; by split=> //; split=> //; split=> //; split=> //; split=> //; split.
have hId i : (id i < id i.+1)%N := ltnSn i.
have [s [g [hs [hG [hGDensity [hGB [hGN [hUG hDG]]]]]]]] := hAny id hId.
have hSame (q : XT -> S) :
    norm_class GX GS U q 1%N -> @is_elliptic_scalar_distribution_density R m U hU T q ->
    forall x, U x -> g x = q x.
  move=> hQ hQD.
  apply: (@elliptic_continuous_scalar_distribution_unique R m U hU T g q _ _ hGDensity hQD).
  - exact: (@elliptic_scalar_class_zero_continuous R m U g (norm_class_continuous hG)).
  - exact: (@elliptic_scalar_class_zero_continuous R m U q (norm_class_continuous hQ)).
have hSameGrad (q : XT -> S) :
    norm_class GX GS U q 1%N -> @is_elliptic_scalar_distribution_density R m U hU T q ->
    forall x, U x -> grad g x = grad q x.
  move=> hQ hQD x hx.
  have h := @elliptic_scalar_family_actual_differential R m U (fun _ => g)
    (fun _ => hG) 0%N x hx.
  have h' := @norm_differential_domain_agreement R X R^o NX NS GX U g q x
    (elliptic_scalar_gradient U g x) (fun y hy => @hSame q hQ hQD y hy) h.
  exact: (esym (@elliptic_scalar_gradient_correct R m U q x _ h')).
exists g; split=> //; split=> //; split=> //; split=> //.
split; move=> K hK hKU e he; apply: elliptic_eventual_subsequence_criterion.
- move=> t ht.
  have [r [q [hr [hQ [hQD [_ [_ [hUF _]]]]]]]] := hAny t ht.
  exists r; split=> //.
  have [N _ hN] := hUF K hK hKU e he.
  exists N=> // i hi x hx.
  rewrite (@hSame q hQ hQD x (hKU x hx)).
  exact: hN i hi x hx.
- move=> t ht.
  have [r [q [hr [hQ [hQD [_ [_ [_ hUD]]]]]]]] := hAny t ht.
  exists r; split=> //.
  have [N _ hN] := hUD K hK hKU e he.
  exists N=> // i hi x hx.
  rewrite (@hSameGrad q hQ hQD x (hKU x hx)).
  exact: hN i hi x hx.
Qed.
End ScalarWeakLimit.
