(** Giusti (2003), Theorem 10.3, p. 353. Apply the local
    signed identities to the compact test pieces subordinate to
    the boundary and interior patches and sum them on the ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormBoundedLinearTopology
  NormDifferentialUP EuclideanLebesgueDimensions Hom Distributions SmoothTestEvaluation SmoothFunctionSupport
  SymmetricMultiIndices SymmetricMonomialTuples DistributionIteratedDerivative TestZeroExtensionSealed
  TestZeroExtensionRange MeasureUP MeasureSubsetIntegral SummableRealFunctionUP EllipticFiniteTestIntegrals.
From GT2001 Require Import WeakDerivative.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction BoundarySmoothTestCover.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryWeakDerivativeCover.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (U : set XT) (Phi : set (set XT)).
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hPhi : forall A, Phi A -> open A.
Hypothesis hCover : (\bigcup_(A in Phi) A) = U.
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation D W hW := (@distribution_smooth_derivatives R X R^o NX NS GX GS W hW).
Local Notation hD W hW := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS W hW).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation Q W hW := (@distribution_test_iterated_derivative R X R^o NX NS GX GS W hW
  (E W hW) (ev W hW) (hE W hW) (D W hW) (hD W hW)).
Local Notation supp := (@smooth_function_support R X R^o NX GX U (DT U hU) (tv U hU)).
Local Notation Int f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).

Definition giusti_10_3_patch_interior (A : set XT) (hA : Phi A) x (hx : A x) :
    norm_domain_interior NX A x :=
  (@norm_domain_interior_neighbourhood R X NX GX A x).2 (open_nbhs_nbhs (conj (@hPhi A hA) hx)).

Theorem giusti_10_3_weak_derivative_from_cover j (alpha : symmetric_indices m j) (u w : X -> R) :
  @locally_integrable R m U u -> @locally_integrable R m U w ->
  (forall (A : set XT) (hA : Phi A),
    @has_weak_derivative R m A (giusti_10_3_patch_interior hA) j alpha u w) ->
  @has_weak_derivative R m U hU j alpha u w.
Proof.
move=> hu hw hWeak; split=> // theta.
pose s := (symmetric_monomial_tuple (@coordinate_basis R m) alpha : seq X).
have [J [F [phi [hPhiSum hLocal]]]] :=
  @giusti_10_3_smooth_test_open_cover R m U hU Phi hPhi hCover theta.
have hPart (i : F) : exists b : R, Int (fun x => u x*tv U hU (Q U hU s (phi i)) x) b /\
    Int (fun x => w x*tv U hU (phi i) x) ((-1)^+j*b).
  have [A [hA hSupp]] := hLocal i.
  have hAU : A `<=` U.
    move=> x hx; rewrite -hCover; by exists A.
  pose hOA := @giusti_10_3_patch_interior A hA.
  pose L := @TestZeroExtension.operator R X R^o NX NS GX GS A U hU hAU
    (E A hOA) (E U hU) (ev A hOA) (ev U hU) (hE A hOA) (hE U hU).
  have hL := @TestZeroExtension.laws R X R^o NX NS GX GS A U hU hAU
    (E A hOA) (E U hU) (ev A hOA) (ev U hU) (hE A hOA) (hE U hU).
  have [psi hPsi] := @test_zero_extension_range R X R^o NX NS GX GS A U hOA hAU
    (E A hOA) (E U hU) (ev A hOA) (ev U hU) (hE A hOA) (hE U hU) L hL (phi i) hSupp.
  have [_ _ ht] := @hWeak A hA.
  have [b [hb0 hb1]] := ht psi.
  have hB := (@giusti_10_3_integral_small_test R m A U hOA hU hAU
    (Q A hOA s psi) u b).2 hb0.
  have hW := (@giusti_10_3_integral_small_test R m A U hOA hU hAU
    psi w ((-1)^+j*b)).2 hb1.
  have eQ := @giusti_10_3_test_extension_iterated R m A U hOA hU hAU s psi.
  change (Q U hU s (L psi) = L (Q A hOA s psi)) in eQ.
  change (Int (fun x => u x*tv U hU (L (Q A hOA s psi)) x) b) in hB.
  change (Int (fun x => w x*tv U hU (L psi) x) ((-1)^+j*b)) in hW.
  rewrite -eQ hPsi in hB; rewrite hPsi in hW.
  by exists b.
have [r hr] := choice hPart.
have hLeft := @elliptic_finite_test_subset_integrals_sum R T Leb hLeb U [the finType of (F : Type)]
  _ r (fun i => (hr i).1).
have hRight := @elliptic_finite_test_subset_integrals_sum R T Leb hLeb U [the finType of (F : Type)]
  _ (fun i => (-1)^+j*r i) (fun i => (hr i).2).
have hEval x (f : F -> DT U hU) : tv U hU (\sum_(i : F) f i) x = \sum_(i : F) tv U hU (f i) x.
  pose Lx := @HomMap R (DT U hU) R^o (fun p => tv U hU p x).
  have hLin : linear (fun p : DT U hU => tv U hU p x).
    move=> a p q.
    exact: (congr1 (fun z : X -> R^o => z x) (@smooth_test_values_linear R X R^o NX NS GX GS U
      (E U hU) (ev U hU) (hE U hU) a p q)).
  pose evx := Lx (introT (asboolP _) hLin).
  change (evx (\sum_(i : F) f i) = \sum_(i : F) evx (f i)).
  exact: linear_sum.
have eLeft : (fun x => \sum_(i : F) u x*tv U hU (Q U hU s (phi i)) x) =
    fun x => u x*tv U hU (Q U hU s theta) x.
  by apply: funext=> x; rewrite -mulr_sumr -hEval -linear_sum hPhiSum.
have eRight : (fun x => \sum_(i : F) w x*tv U hU (phi i) x) = fun x => w x*tv U hU theta x.
  by apply: funext=> x; rewrite -mulr_sumr -hEval hPhiSum.
exists (\sum_(i : F) r i); split.
- by rewrite -eLeft.
by rewrite -eRight mulr_sumr.
Qed.
End BoundaryWeakDerivativeCover.
