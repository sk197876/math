(** OpenAI (2026), Lemmas 2.5 and 2.7. Rescale one coordinate
    system on the reference surface. See blueprint st:scaling. *)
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
  CoordinateTest ScalarMetric DilationMetric SelectionChart.
From Federer Require Import NormDifferentialDirectional NormCoordinateSystemUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationChart.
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
Variables (a : T) (s : R).
Local Notation F := (aer_base_dilation a s).
Local Notation G := (aer_base_inverse a s).
Hypothesis sp : 0 < s.
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Local Notation ball r := [set x : Y | NT x < r].
Local Notation closed := (C (0:T) 4).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation GA := (scalar_absolute_value_norm R).
Variables (A : set Y) (M : T -> H) (Z : set Y) (r A0 L0 : R).
Local Notation J := (fun x => Jac (M x)).
Local Notation J0 := (fun x => (s^+m)^-1 * Jac (s*:M (F x))).
Local Notation L := (fun x => s*:M (F x)).
Local Notation A1 := (F @^-1` A).
Variables (S W : set X) (phi : E -> T) (psi : T -> E) (D : E -> Hom E T).
Local Notation patch t := (psi @` (B a t)).
Local Notation shape := (@aer_chart_maps R n m).

(** Source for [aer_dilation_chart]: blueprint st:scaling.
    Specify the rescaled maps, both differentials and the
    compact parameter set used in the area formula. *)
Definition aer_dilation_chart : shape := {|
  aer_chart_neighbourhood := W;
  aer_chart_parameters := A1;
  aer_chart_inverse := fun y => G (phi y);
  aer_chart_map := fun x => psi (F x);
  aer_chart_inverse_derivative := fun y => s^-1*:D y;
  aer_chart_derivative := L;
  aer_chart_compact := closed
|}.

Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cm : norm_class GT GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (D y))
  (dm : forall x, A x -> has_norm_differential NT N A psi x (M x))
  (ow : open W) (za : Z `<=` A)
  (bounds : aer_base_metric_bounds A M Z r A0 L0).

(** Source for [aer_dilation_selection_chart]: blueprint st:scaling
    and lt:config. The same constants apply at all smaller
    radii when the closed fourfold enlargement lies in Z. *)
Theorem aer_dilation_selection_chart :
  s <= r -> r <= L0 -> C a (4*s) `<=` Z ->
  aer_selection_chart A0 L0 S (patch s) (patch (4*s)) s aer_dilation_chart.
Proof.
move=> sr rl room.
have sub : B a (4*s) `<=` Z by move=> x hx; exact (@room _ (ltW hx)).
have ca : C a (4*s) `<=` A by move=> x hx; exact (@za _ (@room _ hx)).
have [compact0 small inside] := aer_dilation_closed sp ca.
have sys := aer_base_coordinate_system a sp chart.
have cm0 := aer_dilation_derivative_class a s cm.
have cj := aer_chart_volume_class chart cm dc dm.
have metric := aer_dilation_metric sp bounds sub za sr cm cj.
have jac := aer_dilation_volume_bounds sp bounds sub.
have first := aer_dilation_open_image a sp psi 1.
rewrite mul1r in first.
have last := aer_dilation_open_image a sp psi 4.
have sl := le_trans sr rl.
rewrite /aer_selection_chart /aer_dilation_chart /=.
split=> //; split=> //; split.
- move=> y wy; exact (aer_base_inverse_differential GT GN a s (@dc y wy)).
split.
- move=> x ax; exact (aer_base_preimage_differential GT GN (@dm (F x) ax)).
exact (conj compact0 (conj small (conj inside (conj ow
  (conj sp (conj sl (conj metric (conj jac (conj first last))))))))).
Qed.
End DilationChart.
