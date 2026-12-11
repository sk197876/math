(** Federer (1969), 5.2.3, p. 535: the squared localized
    cutoff has integral one in the centre variable, as in
    the two-way averaging calculation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric EuclideanLebesgueDimensions
  SmoothingKernelUP SmoothingDilationUP SmoothingDilationSealed SmoothingDilationIntegral
  EuclideanReflectionTranslation InvariantRealIntegral MeasureIntegralUP SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [elliptic_kernel_cutoff]: the amplitude of the
    cutoff in Federer 5.2.3, p. 535, is epsilon^(-m/2), the
    square root of the amplitude of the kernel in 4.1.2. *)
Definition elliptic_kernel_cutoff (R : realType) m
    (psi : R_n R m -> R) (epsilon : R) (z : R_n R m) : R :=
  Num.sqrt ((epsilon ^+ m)^-1) * psi (epsilon^-1 *: z).

(** Source for [elliptic_kernel_cutoff_squares_to_dilation]:
    the square of the translated cutoff in Federer 5.2.3,
    p. 535, is the dilation of the original smoothing kernel. *)
Lemma elliptic_kernel_cutoff_squares_to_dilation (R : realType) m
    (psi : R_n R m -> R) (epsilon : R) :
  0 < epsilon ->
  (fun z => elliptic_kernel_cutoff psi epsilon z ^+ 2) =
  @SmoothingDilation.value R m (fun z => psi z ^+ 2) epsilon.
Proof.
move=> hE; apply: funext=> z.
rewrite (@SmoothingDilation.laws R m (fun z => psi z ^+ 2) epsilon hE z).
have hPos : 0 < (epsilon ^+ m) by apply: exprn_gt0.
have hInv : 0 < (epsilon ^+ m)^-1 by rewrite invr_gt0.
have hAmp := ltW hInv.
by rewrite /elliptic_kernel_cutoff exprMn (sqr_sqrtr hAmp).
Qed.

(** Source for [elliptic_kernel_cutoff_mass_in_centres]: the
    translated cutoff in Federer 5.2.3, p. 535, integrates
    to one in the centre variable after squaring. It uses the
    same reflection and translation as convolution in 4.1.2. *)
Theorem elliptic_kernel_cutoff_mass_in_centres (R : realType) m
    (psi : R_n R m -> R) (epsilon : R) (x : R_n R m) :
  0 < epsilon -> is_smoothing_kernel (fun z => psi z ^+ 2) ->
  is_measure_integral (@euclidean_lebesgue_measure R m)
    (real_total_integrand (fun b => elliptic_kernel_cutoff psi epsilon (x - b) ^+ 2)) (1 : R)%:E.
Proof.
move=> hE hPsi.
pose mu := @euclidean_lebesgue_measure R m.
pose hm := euclidean_lebesgue_is_measure R m.
pose T := inner_metric_space (@euclidean_inner_productP R m).
pose phi := (fun z => psi z ^+ 2).
pose family := @SmoothingDilation.value R m phi.
have hi := @smoothing_dilation_integral_one R m phi family hPsi
  (@SmoothingDilation.laws R m phi) epsilon hE.
have hEq := elliptic_kernel_cutoff_squares_to_dilation psi hE.
rewrite /family /phi -hEq in hi.
exact: (@invariant_real_total_integral R T mu hm (fun y => x - y) _ 1
  (can_inj (@euclidean_reflection_translation_involutive R m x))
  (@euclidean_reflection_translation_measure R m x) hi).
Qed.
