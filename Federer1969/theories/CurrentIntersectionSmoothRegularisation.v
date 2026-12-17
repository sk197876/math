(** Federer (1969), 4.3.20, p. 461. Equalities of two
    fixed compact-test actions pass from the smooth Lebesgue
    currents to the original first factor by regularisation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals.
From mathcomp Require Import lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentVectorSpaces CurrentSmoothLebesgue
  SmoothingKernelSealed SmoothingDilationSealed CurrentSmoothingOperators
  CurrentSmoothingSmoothDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothRegularisation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation U := (@setT X).
Local Notation hU := (fun x : X => fun _ : True =>
  @norm_full_domain_interior R X (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C := (@current_space R h2 n U hU k).
Local Notation DT := (@current_test_space R h2 n U hU k).
Local Notation action := (@current_value R h2 n U hU k).
Local Notation V := (@current_vector_smooth_space R h2 n U hU k).
Local Notation L := (@current_smooth_lebesgue_map R h2 n k).
Local Notation phi := (@SmoothingKernel.value R n).
Local Notation hPhi := (@SmoothingKernel.laws R n).
Local Notation family := (@SmoothingDilation.value R n phi).
Local Notation hFamily := (@SmoothingDilation.laws R n phi).

(** Source for [current_intersection_smooth_regularisation]:
    the weak regularisation of the first factor in Federer 4.3.20,
    p. 461, using the test convergence and smooth density of 4.1.2,
    p. 347, recalled in 4.1.18, p. 374. *)
Lemma current_intersection_smooth_regularisation (sigma rho : DT) c :
  (forall xi : V, action (L xi) sigma = c * action (L xi) rho) ->
  forall S : C, action S sigma = c * action S rho.
Proof.
move=> hSmooth S.
pose tau := sigma - c*:rho.
have eValue (T : C) : action T tau = action T sigma - c * action T rho.
  by rewrite /tau (linB (hom_linear (action T))) (linZ (hom_linear (action T))).
apply/eqP; rewrite -subr_eq0 -eValue.
apply/negPn/negP=> h.
have hSize : 0 < `|action S tau| by rewrite normr_gt0.
have [r [hr hNear]] := @current_smoothing_weak_test_limit R h2 n k phi family hPhi hFamily
  S tau _ hSize.
have hr0 : 0 < r/2 by rewrite divr_gt0 // ltr0n.
have hr1 : r/2 < r by lra.
have [xi eS] := @current_smoothing_smooth_lebesgue_exists R h2 n k phi family hPhi hFamily
  (r/2) hr0 S.
have hError := hNear (r/2) hr0 hr1.
by rewrite eS (eValue (L xi)) (hSmooth xi) subrr sub0r normrN ltxx in hError.
Qed.
End CurrentIntersectionSmoothRegularisation.
