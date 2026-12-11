(** Gilbarg and Trudinger (2001), §7.5, p. 154.
    The zero extension retains the weak derivative when the compact
    approximants and their derivatives converge in L1 on the domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerMetric InnerNorm RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormOpenDomainLaws SymmetricMultiIndices
  EuclideanDistributionMeasureContext RealMetricBackground TopologicalBorel
  MeasureUP MeasureBasic MeasureRestriction MeasureSplit MeasureIntegralUP MeasureIntegralBounds
  MeasureSubsetIntegral PartialZeroExtension ExtendedRealOrderTopology MeasureAlmostUP MeasurableFunctionUP SummableRealFunctionUP
  SummableRealNormed TotalScalarMeasurability TotalScalarCutoff RealSubsetIntegralGraph
  RestrictedIntegralIdentity RestrictedFunctionMeasurability SummableSubsetRestriction
  MeasureNonnegativeSubsetBound RealTotalCharacteristicBounds
  ExtendedRealOrderLimit RealErrorOrderLimit RealScalarOrderLimits.
From GT2001 Require Import WeakDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ZeroExtension.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation full := (setT : set XT).
Local Notation hFull := (fun x (_ : full x) => @norm_full_domain_interior R X NX x).
Variable U : set XT.
Hypothesis hU : measure_measurable Leb (U : set T).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation cut f := (total_scalar_cutoff (U : set T) f).

Local Lemma compact_eucl_measurable (K : set XT) :
  compact K -> measure_measurable Leb (K : set T).
Proof.
move=> hK; apply: (@euclidean_distribution_measure_borel R n K).
exact: closed_borel_set (compact_closed (@metric_hausdorff R XT) hK).
Qed.

Local Lemma gt_zero_extension_integral (g : T -> R) (a : R) :
  is_measure_integral mu (real_total_integrand g) a%:E ->
  is_measure_integral Leb (real_total_integrand (cut g)) a%:E.
Proof.
move=> hg.
apply: (@real_subset_integral_total R T Leb U g (cut g) a%:E
  (@total_scalar_cutoff_on R T U g) (@total_scalar_cutoff_off R T U g)).1.
exact: ((@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hU).1 hg).
Qed.

Local Lemma gt_zero_extension_locally_integrable (g : T -> R) (a : R) :
  is_measure_integral mu (real_total_integrand g) a%:E ->
  @locally_integrable R n full (cut g).
Proof.
move=> hg.
have h := gt_zero_extension_integral hg.
rewrite /locally_integrable.
have e : measure_restrict Leb (full : set T) = Leb.
  by apply: funext=> S; rewrite /measure_restrict setTI.
rewrite e; split.
- exact: (@total_scalar_real_measurable R T Leb hLeb _
    (@real_integrand_measurable_scalar_norm R T Leb hLeb _ h.1)).
move=> K hK _.
have hKm := compact_eucl_measurable hK.
have [b hb] := @summable_measurable_zero_extension R T Leb hLeb K
  (real_total_integrand (cut g)) hKm (ex_intro _ a h).
exists b.
exact: ((@restricted_integral_zero_extension_iff R T Leb hLeb K _ _ hKm).2 hb).
Qed.

Local Lemma gt_zero_extension_local_limit (u : nat -> T -> R) (g : T -> R) (a : nat -> R) :
  (forall j, is_measure_integral mu (real_total_integrand (fun x => `|u j x-g x|)) (a j)%:E) ->
  extended_order_limit (fun j => (a j)%:E) 0 ->
  @locally_lone_converges R n full (fun j => cut (u j)) (cut g).
Proof.
move=> hu ha K hK _.
have hKm := compact_eucl_measurable hK.
have hWhole j : is_measure_integral Leb
    (real_total_integrand (fun x => `|cut (u j) x-cut g x|)) (a j)%:E.
  have h := gt_zero_extension_integral (hu j).
  have he : cut (fun x => `|u j x-g x|) = (fun x => `|cut (u j) x-cut g x|).
    apply: funext=> x; case: (pselect (U x))=> hx.
    - by rewrite !total_scalar_cutoff_on.
    - by rewrite !total_scalar_cutoff_off // subrr normr0.
  by rewrite -he.
have hEach j : exists b : R, is_measure_subset_integral Leb (K : set T)
    (real_total_integrand (fun x => `|cut (u j) x-cut g x|)) b%:E /\ 0 <= b <= a j.
  have hNN := @real_total_nonnegative_almost R T Leb hLeb
    (fun x => `|cut (u j) x-cut g x|) (fun _ => normr_ge0 _).
  have [hI [h0 hLe]] := @nonnegative_zero_extension_integral_bound R T Leb hLeb K
    _ (a j)%:E hKm (hWhole j) hNN.
  pose bE := measure_lower_integral Leb (partial_function_zero_extension
    (0 : extended_real_line R)%E (K : set T)
    (real_total_integrand (fun x => `|cut (u j) x-cut g x|))).
  have hFin : bE \is a fin_num.
    rewrite (ge0_fin_numE h0); exact: le_lt_trans hLe (ltry _).
  exists (fine bE); rewrite fineK //.
  split; first exact: hI.
  apply/andP; split; first by rewrite -lee_fin fineK.
  by rewrite -lee_fin fineK.
have [b hb] := choice hEach.
exists b; split; first by move=> j; exact: (hb j).1.
have hBound j : `|b j - 0| <= 1 * a j.
  by have /andP [h0 hLe] := (hb j).2; rewrite subr0 mul1r ger0_norm.
apply: real_integral_error_comparison_limit hBound _.
by move: (real_scalar_order_limit 1 ha); rewrite mulr0.
Qed.

Theorem gt_7_5_zero_extension_weak_derivative i (alpha : symmetric_indices n i)
    (u v : T -> R) (f g : nat -> T -> R) (a b : R) (eu ev : nat -> R) :
  is_measure_integral mu (real_total_integrand u) a%:E ->
  is_measure_integral mu (real_total_integrand v) b%:E ->
  (forall j, is_measure_integral mu (real_total_integrand (fun x => `|f j x-u x|)) (eu j)%:E) ->
  (forall j, is_measure_integral mu (real_total_integrand (fun x => `|g j x-v x|)) (ev j)%:E) ->
  extended_order_limit (fun j => (eu j)%:E) 0 ->
  extended_order_limit (fun j => (ev j)%:E) 0 ->
  (forall j, @has_weak_derivative R n full hFull i alpha (cut (f j)) (cut (g j))) ->
  @has_weak_derivative R n full hFull i alpha (cut u) (cut v).
Proof.
move=> hu hv hfu hgv heu hev hDer.
exact: (@gt_7_4_weak_derivative_of_local_lone_limit R n full hFull i alpha
  (cut u) (cut v) (fun j => cut (f j)) (fun j => cut (g j))
  (gt_zero_extension_locally_integrable hu) (gt_zero_extension_locally_integrable hv)
  (gt_zero_extension_local_limit hfu heu) (gt_zero_extension_local_limit hgv hev) hDer).
Qed.
End ZeroExtension.
