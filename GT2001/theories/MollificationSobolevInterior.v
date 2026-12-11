(** Gilbarg and Trudinger (2001), Lemmas 7.2–7.3 and §7.6, pp. 149–154.
    The local classical derivatives of the actual regularisation
    approach the represented weak derivatives in the Lebesgue norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormRegularity
  EuclideanLebesgueDimensions ContinuousMultilinearSealed SymmetricMultiIndices NormHigherMultiPartialUP
  SmoothingKernelSealed SmoothingDilationSealed
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  TotalScalarLpAlmostEquality MeasureLpAlmostEquality
  AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative LocalMollification.
From GT2001 Require Import MollificationLpRestriction MollificationDomainConvergence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevInterior.
Variables (R : realType) (n i : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation E := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation phi := (@SmoothingKernel.value R n).
Local Notation psi := (@SmoothingDilation.value R n phi).
Local Notation ev := (fun i => @ContinuousMultilinear.evaluation R i X R^o NX NS GX GS).
Local Notation ZN := (fun i => @ContinuousMultilinear.norm R i X R^o NX NS GX GS).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation V h := (@gt_7_3_interior_domain R n U h).
Local Notation nu := (measure_restrict Leb (U : set T)).
Local Notation hn := (measure_restrict_is_measure hm (U : set T)).
Variables (A : set T) (p r : R).
Hypotheses (hAM : measure_measurable Leb A) (hr : 0 < r) (hA : A `<=` V r).
Local Notation mu := (measure_restrict Leb A).
Local Notation ha := (measure_restrict_is_measure hm A).
Local Notation L m t := (total_scalar_lp m t%:E).
Local Notation N m t := (finite_total_scalar_lp_norm m t%:E).

Local Lemma inner_domain_norm_compare t (f g : X -> R) :
  1 <= t -> L nu t f -> (forall x, A x -> f x=g x) -> L mu t g /\ N mu t g <= N nu t f.
Proof.
move=> hp hf hEq.
have hAU : A `<=` U.
  move=> x hx.
  have [d [hd hB]] := @hA x hx.
  apply: hB; by rewrite subrr inner_norm0; exact: ltW (lt_trans hr hd).
have eM : measure_restrict nu A = mu.
  apply: funext=> Q; rewrite /measure_restrict setIA.
  have -> : U `&` A=A by apply/seteqP; split=> x; [by move=> [_ h]|move=> h; exact: (conj (@hAU x h) h)].
  by [].
have [hF hBound] := @gt_7_2_restriction_lp_bound R T nu hn t hp A
  (@measure_restrict_measurable R T Leb (U : set T) A hAM) f hf.
rewrite eM in hF hBound.
have hAlmost : measure_almost_everywhere mu [set x : T | f x=g x].
  apply: (@measure_almost_everywhere_mono R T mu ha _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hm A)).
  exact: hEq.
have hEqF : measure_almost_equal mu (total_scalar_function f) (total_scalar_function g).
  apply: (@measure_almost_everywhere_mono R T mu ha _ _ _ hAlmost)=> x hx.
  exists (f x); split=> //; by rewrite hx.
have hG := @measure_lp_function_almost_equal R T R^o NS GS mu ha t _ _
  ((@total_scalar_lp_finite_equivalence R T mu ha t f).1 hF) hEqF.
have hGL := (@total_scalar_lp_finite_equivalence R T mu ha t g).2 hG.
split=> //.
by rewrite /finite_total_scalar_lp_norm -(@total_scalar_lp_norm_almost_equal R T mu ha t%:E f g hF hGL hAlmost).
Qed.

Section MixedExponents.
Variable t : R.

Theorem gt_7_6_mollification_partial_converges_mixed (alpha : symmetric_indices n i) (f w : X -> R) :
  1 < t -> 1 < p -> L nu t f -> L nu p w ->
  @has_weak_derivative R n U hU i alpha f w ->
  exists (g q : R -> X -> R),
    (forall h, 0 < h -> norm_class_all_orders GX GS (V h) (g h) /\
      forall y, V h y ->
        is_measure_subset_integral Leb (U : set T)
          (real_total_integrand (fun z => f z * psi h (y-z))) (g h y)%:E /\
        is_measure_subset_integral Leb (U : set T)
          (real_total_integrand (fun z => w z * psi h (y-z))) (q h y)%:E /\
        has_norm_multi_partial NX ev ZN (V h) (g h) alpha y (q h y)) /\
    forall epsilon, 0 < epsilon -> exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
      (L mu t (fun x => g h x-f x) /\ N mu t (fun x => g h x-f x) < epsilon) /\
      (L mu p (fun x => q h x-w x) /\ N mu p (fun x => q h x-w x) < epsilon).
Proof.
move=> ht hp hf hw hWeak.
have hExist h : exists v : (X -> R)*(X -> R), 0 < h ->
    norm_class_all_orders GX GS (V h) v.1 /\
    forall y, V h y ->
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun z => f z * psi h (y-z))) (v.1 y)%:E /\
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun z => w z * psi h (y-z))) (v.2 y)%:E /\
    has_norm_multi_partial NX ev ZN (V h) v.1 alpha y (v.2 y).
  case: (pselect (0<h))=> hh; last by exists ((fun _ => 0),(fun _ => 0)); move=> hBad; exfalso; exact: hh hBad.
  have [g [q [hg hq]]] := @gt_7_3_mollification R n U hU h i alpha f w hh hWeak.
  by exists (g,q).
have [v hv] := choice hExist.
pose g h := (v h).1.
pose q h := (v h).2.
exists g,q; split.
- move=> h hh; split; first exact: (hv h hh).1.
  exact: (hv h hh).2.
have [F [hFI hF]] := @gt_7_2_domain_mollification_lp_converges R n phi psi
  (@SmoothingKernel.laws R n) (@SmoothingDilation.laws R n phi) t ht U hUM f hf.
have [W [hWI hW]] := @gt_7_2_domain_mollification_lp_converges R n phi psi
  (@SmoothingKernel.laws R n) (@SmoothingDilation.laws R n phi) p hp U hUM w hw.
move=> epsilon he.
have [dF [hdF hDF]] := hF epsilon he.
have [dW [hdW hDW]] := hW epsilon he.
exists (Num.min r (Num.min dF dW)); split; first by rewrite !lt_min hr hdF hdW.
move=> h hh; rewrite !lt_min=> /and3P [hR hLF hLW].
have hWithin : A `<=` V h.
  move=> x hx; have [d [hd hD]] := @hA x hx.
  by exists d; split; [exact: lt_trans hR hd|exact: hD].
have hFEq x : A x -> F h x=g h x.
  move=> hx; exact: EFin_inj (measure_integral_unique (hFI h hh x) ((hv h hh).2 x (hWithin x hx)).1).
have hWEq x : A x -> W h x=q h x.
  move=> hx; exact: EFin_inj (measure_integral_unique (hWI h hh x) ((hv h hh).2 x (hWithin x hx)).2.1).
have [hFL hFBound] := hDF h hh hLF.
have [hWL hWBound] := hDW h hh hLW.
have hFerr := @total_scalar_lp_subtract R T nu hn t%:E _ _ hFL hf.
have hWerr := @total_scalar_lp_subtract R T nu hn p%:E _ _ hWL hw.
have [hGL hGerr] := @inner_domain_norm_compare t (fun x => F h x-f x)
  (fun x => g h x-f x) (ltW ht) hFerr (fun x hx => congr1 (fun s => s-f x) (hFEq x hx)).
have [hQL hQerr] := @inner_domain_norm_compare p (fun x => W h x-w x)
  (fun x => q h x-w x) (ltW hp) hWerr (fun x hx => congr1 (fun s => s-w x) (hWEq x hx)).
exact: conj (conj hGL (le_lt_trans hGerr hFBound)) (conj hQL (le_lt_trans hQerr hWBound)).
Qed.
End MixedExponents.

Theorem gt_7_6_mollification_partial_converges (alpha : symmetric_indices n i) (f w : X -> R) :
  1 < p -> L nu p f -> L nu p w ->
  @has_weak_derivative R n U hU i alpha f w ->
  exists (g q : R -> X -> R),
    (forall h, 0 < h -> norm_class_all_orders GX GS (V h) (g h) /\
      forall y, V h y ->
        is_measure_subset_integral Leb (U : set T)
          (real_total_integrand (fun z => f z * psi h (y-z))) (g h y)%:E /\
        is_measure_subset_integral Leb (U : set T)
          (real_total_integrand (fun z => w z * psi h (y-z))) (q h y)%:E /\
        has_norm_multi_partial NX ev ZN (V h) (g h) alpha y (q h y)) /\
    forall epsilon, 0 < epsilon -> exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
      (L mu p (fun x => g h x-f x) /\ N mu p (fun x => g h x-f x) < epsilon) /\
      (L mu p (fun x => q h x-w x) /\ N mu p (fun x => q h x-w x) < epsilon).
Proof.
move=> hp hf hw hWeak.
exact: (@gt_7_6_mollification_partial_converges_mixed p alpha f w hp hp hf hw hWeak).
Qed.
End SobolevInterior.
