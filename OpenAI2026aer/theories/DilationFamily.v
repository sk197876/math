(** OpenAI (2026), Lemma 2.7. Supply all rescaled charts
    and all interior balls from one choice of coordinates.
    See blueprint lt:config. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom NormRegularity NormDifferentialUP
  NormClassOneUP.
From Federer Require Import NormAffineDilationDifferentials NormRegularityOperations
  NormDifferentialChain NormDifferentialLocal NormDifferentialArithmetic
  NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLinearJacobian FiniteCoordinates
  HilbertFormCompactness EuclideanHomOperator InnerNormInequalities.
From Federer Require Import CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact.
From OpenAI2026aer Require Import BaseDilation DilationBall DilationJacobian
  CoordinateTest ScalarMetric DilationMetric SelectionChart DilationChart
  HeightCoordinates SelectionInterior SelectionStep NearestTube DilationRoom.
From Federer Require Import MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Federer1959 Require Import NearestPointContinuity.
From Federer Require Import NormDifferentialDirectional NormCoordinateSystemUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationFamily.
Variables (R : realType) (m n : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation T := (R_n R m).
Local Notation E := (R_n R n).
Local Notation H := (Hom T E).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation e := (@coordinate_basis R m).
Variables (S U W : set X) (A : set Y) (phi : E -> T) (psi : T -> E).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (B y r)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation bundle := (@metric_subset R GB (pt @^-1` U)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Variables (V : set bundle -> \bar R) (j : nat) (Z0 : E -> Hom E (R_n R j)).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation supp := (U `&` measure_support weight).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation NJ := (inner_norm (@euclidean_inner_productP R j)).
Variables (a : T) (s h0 G0 L : R).
Local Notation room y r := (aer_selection_room S V (patch y r) r Z0 h0 G0 (patch y (r/2))).
Variables (M : T -> H) (D : E -> Hom E T) (A0 L0 k : R).
Variable tube : @aer_nearest_tube R n m S U k.
Local Notation Z := (C a (4*(4*s))).
Local Notation lev y r := (aer_dilation_chart y r A M W phi psi D).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cm : norm_class GT GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (D y))
  (dm : forall x, A x -> has_norm_differential NT N A psi x (M x))
  (ow : open W) (za : Z `<=` A)
  (bounds : aer_base_metric_bounds A M Z (4*s) A0 L0)
  (sp : 0 < s) (sl : 4*s <= L0)
  (base : aer_base_room S W phi psi V Z0 a s h0 G0 L)
  (ln : 0 <= L) (hp : 0 < h0) (small : 4*L*h0 <= 1).

(** Source for [aer_dilation_enclosure]: blueprint lt:config.
    Closed fourfold enlargements stay in the compact set
    of the chart used for the scalar selection. *)
Lemma aer_dilation_enclosure (y : Y) (r : R) :
  0 < r <= s -> B y (4*r) `<=` B a (4*s) -> C y (4*r) `<=` Z.
Proof.
move=> /andP[rp rs] sub x hx.
have hy : B y (4*r) y by rewrite /metric_open_ball /= mdistxx mulr_gt0.
have ay := sub _ hy.
apply: (le_trans (metric_triangle (a:Y) y x)).
apply: (le_trans (lerD (ltW ay) (le_trans hx (ler_wpM2l (ler0n R 4) rs)))).
rewrite -[4*s+4*s]mulr2n -[(4*s)*+2]mulr_natl.
exact (ler_wpM2r (mulr_ge0 (ler0n R 4) (ltW sp))
  (ltac:(by rewrite ler_nat) : (2:R) <= 4)).
Qed.

(** Source for [aer_dilation_family]: blueprint lt:config,
    eq:lt:ball-input. All members of the family have the
    same chart constants and the same room coefficients. *)
Theorem aer_dilation_family :
  aer_chart_family A0 L0 h0 S V Z0 G0 psi a s.
Proof.
move=> y r rs sub.
have big : s <= 4*s by apply: (ler_peMl (ltW sp)); rewrite ler1n.
have wide : B a (4*s) `<=` A.
  move=> z hz; exact (@za _ (le_trans (ltW hz) (ler_wpM2l (ler0n R 4) big))).
exists (lev y r); split.
- exact (aer_dilation_selection_chart (andP rs).1 chart cm dc dm ow za bounds
    (le_trans (andP rs).2 big) sl (aer_dilation_enclosure rs sub)).
exact (aer_dilation_room tube chart wide base ln hp small rs sub).
Qed.

(** Source for [aer_dilation_enlarged]: blueprint lt:config.
    At the largest radius the same construction supplies
    the chart for Lemma 2.5. *)
Theorem aer_dilation_enlarged :
  aer_selection_chart A0 L0 S (patch a (4*s)) (patch a (4*(4*s)))
    (4*s) (lev a (4*s)).
Proof.
have pos := mulr_gt0 (ltr0n R 4) sp.
exact (aer_dilation_selection_chart pos chart cm dc dm ow za bounds
  (lexx _) sl (@subset_refl Y Z)).
Qed.
End DilationFamily.
