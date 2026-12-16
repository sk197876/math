(** OpenAI (2026), Lemma 2.7. Interior room in all the
    subballs of one coordinate system. See blueprint lt:config. *)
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
  HeightCoordinates SelectionInterior SelectionStep NearestTube.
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

Section DilationRoom.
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

(** Source for [aer_base_room]: blueprint st:scaling and
    lt:config. Require the projected points to remain in
    the coordinate neighbourhood and bound the changes of
    the base and height coordinates at the largest radius. *)
Definition aer_base_room :=
  forall x, supp x -> patch a (4*s) (p x) ->
  forall z, U z -> mdist x z < 2*(h0*s) ->
    [ /\ W (p z), @mdist R Y (phi (p x)) (phi (p z)) <= L * mdist x z &
      NJ (g x-g z) <= G0 * mdist x z ].

(** Source for [aer_room_radius]: blueprint lt:config.
    The displacement of the base point uses at most half
    the radius of the patch. *)
Lemma aer_room_radius (r d : R) :
  0 <= L -> 4*L*h0 <= 1 -> 0 < r -> d < 2*(h0*r) -> L*d <= r/2.
Proof.
move=> ln small rp dist.
apply: (le_trans (ler_wpM2l ln (ltW dist))).
rewrite ler_pdivlMr //.
have le := ler_wpM2r (ltW rp) small.
rewrite mul1r in le.
have eq : L*(2*(h0*r))*2 = 4*L*h0*r by ring.
by rewrite eq.
Qed.

Variables (k : R) (tube : @aer_nearest_tube R n m S U k).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (wide : B a (4*s) `<=` A) (base : aer_base_room)
  (ln : 0 <= L) (hp : 0 < h0) (small : 4*L*h0 <= 1).

(** Source for [aer_dilation_room]: blueprint lt:config.
    The support point may be over any point of the concentric
    half of the patch. *)
Theorem aer_dilation_room (y : Y) (r : R) :
  0 < r <= s -> B y (4*r) `<=` B a (4*s) -> room y r.
Proof.
move=> /andP[rp rs] sub x sx [v iv eq].
have hr : r/2 < r by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
have rr : r <= 4*r by apply: (ler_peMl (ltW rp)); rewrite ler1n.
have av := sub _ (lt_le_trans (lt_trans iv hr) rr).
have ax : patch a (4*s) (p x) by exists v.
have px : phi (p x) = v by rewrite -eq (norm_coordinate_cancel chart (@wide _ av)).
have le := ler_wpM2l (ler0n R 2) (ler_wpM2l (ltW hp) rs).
split.
- move=> z near uz.
  have [wz local _] := @base x sx ax z uz (lt_le_trans near le).
  exists (phi (p z)); last exact (norm_coordinate_base_inverse chart (aer_tube_range tube uz) wz).
  apply: (le_lt_trans (metric_triangle y v (phi (p z)))).
  rewrite px in local.
  have hi := ltr_leD iv (le_trans local (aer_room_radius ln small rp near)).
  by rewrite -splitr in hi.
move=> z near uz.
have le2 : h0*r <= 2*(h0*r) by apply: (ler_peMl (ltW (mulr_gt0 hp rp))); rewrite ler1n.
have [_ _ change] := @base x sx ax z uz (lt_le_trans near (le_trans le2 le)).
exact change.
Qed.
End DilationRoom.
