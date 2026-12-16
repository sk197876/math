(** OpenAI (2026), Section 5.3.
    Bounds on the Gaussian fields used in the height tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace HorizontalFrame HorizontalChart HorizontalContraction GaussianCutoff
  HeightGaussianFlux.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessGaussianDerivatives.
Variables (R : realType) (m : nat).
Local Notation T := (R_n R m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation NT := (inner_norm hA).
Local Notation Y := (inner_metric_space hA).
Local Notation OT := (@euclidean_operator_norm R m m).
Local Notation ba := (@coordinate_basisP R m).
Variables (x : Y) (s : R) (K : set Y) (h : R) (f eta : Y -> R)
  (df : T -> Hom T R^o).
Hypotheses (sp : 0 < s) (s1 : s <= 1) (cut : aer_chart_cutoff x K h f eta df).
Local Notation gg := (aer_local_gaussian x s f).
Local Notation u := (aer_gaussian_direction x s).
Local Notation field := (aer_cutoff_field x s f).
Local Notation W := (aer_gaussian_weight x s f).
Local Notation tail := (aer_gaussian_weight x s eta).
Local Notation G := (@aer_gaussian R Y x s m).

(** Source for [aer_excess_cutoff_field]: blueprint
    eq:lt:horizontal-height-error. The bound without u
    is used in the divergence error, which need not
    contain the tilt. *)
Theorem aer_excess_cutoff_field y :
    (5 < mdist x y -> f y = 0) ->
    NT (field y) = s*NT (u y)*gg y /\ NT (field y) <= 5*gg y.
Proof.
move=> off.
have gn : 0 <= gg y := mulr_ge0 (andP (aer_cutoff_values cut _)).1
  (ltW (aer_gaussian_positive x m sp y)).
rewrite (aer_gaussian_radial_factor x f sp y) inner_normZ
  (ger0_norm (mulr_ge0 gn (ltW sp))).
split; first by ring.
rewrite (aer_gaussian_direction_norm x y sp) -mulrA [s*(_/s)]mulrC divfK
  ?(gt_eqF sp) // mulrC.
case: (lerP (mdist x y) 5)=> le; first exact (ler_wpM2r gn le).
by rewrite /aer_local_gaussian (off le) !mul0r !mulr0.
Qed.

(** Source for [aer_excess_cutoff_derivative]: blueprint
    eq:lt:horizontal-height-error and eq:lt:chart-tail. *)
Theorem aer_excess_cutoff_derivative (y : Y) (D : Hom T T) :
    has_norm_differential NT NT setT field y D ->
    0 <= OT D <= W y+tail y.
Proof.
move=> deriv.
have [L [_ _ size diff]] := aer_cutoff_differential_split sp cut s1 deriv.
have pos := @aer_gaussian_weight_nonnegative R m x s sp eta y (aer_cutoff_positive cut y).
have body := @aer_gaussian_weight_nonnegative R m x s sp f y (andP (aer_cutoff_values cut y)).1.
apply/andP; split; first exact (hom_operator_norm_nonnegative hA hA ba D).
apply: (@hom_operator_norm_least R T T _ _ hA hA m _ ba _ _ (addr_ge0 body pos))=> w.
have op := le_trans (hom_operator_norm_bound hA hA ba L w)
  (ler_wpM2r (inner_norm_nonnegative hA _) size).
have tri := inner_norm_triangle hA (D w-L w) (L w).
rewrite subrK in tri.
by rewrite mulrDl addrC; exact (le_trans tri (lerD (diff w) op)).
Qed.

(** Source for [aer_excess_cutoff_gradient]: blueprint
    eq:lt:normal-error. The derivative of the Gaussian
    contributes one inverse radius. *)
Theorem aer_excess_cutoff_gradient (y b : T) :
    NT b <= eta y ->
    NT (G y *: b - (gg y/s) *: u y) <= tail y+gg y/s*NT (u y).
Proof.
move=> bound.
have gp := ltW (aer_gaussian_positive x m sp y).
have gn : 0 <= gg y := mulr_ge0 (andP (aer_cutoff_values cut _)).1 gp.
apply: (le_trans (inner_norm_triangle hA _ _)).
rewrite inner_normN !inner_normZ (ger0_norm gp) (ger0_norm (divr_ge0 gn (ltW sp))) lerD2r.
apply: (le_trans (ler_wpM2l gp bound)); rewrite mulrC.
apply: (ler_peMr (mulr_ge0 (aer_cutoff_positive cut y) gp)).
by rewrite lerDl sqr_ge0.
Qed.
End ExcessGaussianDerivatives.
