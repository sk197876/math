(** Menne (2013), Lemma 3.6, p. 725. Use the actual weak
    gradient of the difference from an affine comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions Hom FiniteCoordinates
  SphereIntegralParametric FieldCoordinateFunctional
  MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpClosure.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification.
From Menne2013 Require Import AffineBallWeakData.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AffineGradientCoordinates.
Variables (R : realType) (m k : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variables (a : T) (r : R).
Local Notation U := [set x : T | NX (x-a) < r].
Local Notation hU := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation Lp p := (total_scalar_lp mu p%:E).
Local Notation W j := (has_weak_derivative hU (gt_one_coordinate_multiindex j)).
Local Notation E F i j := (fun x : X => F x (ex i) j).
Local Notation Uj v j := (fun x : X => v x j).
Local Notation Dq z h F := (fun x : X => h^-1*:(F (z+x)-F x)).

Theorem menne_3_6_affine_gradient_coordinates (p : R) (u : X -> Y) (F : X -> H)
    (b : Y) (A : H) :
  (0 < m)%N -> 0 < r -> 1 < p ->
  (forall j, Lp p (Uj u j)) ->
  (forall i j, Lp p (E F i j) /\ W i (Uj u j) (E F i j)) ->
  let v (x : X) := u x-(A x+b) in
  let G (x : X) := F x-A in
  (forall j, Lp p (Uj v j)) /\
  (forall i j, Lp p (E G i j) /\ W i (Uj v j) (E G i j)).
Proof.
move=> hm0 hr hp hu hWeak v G.
have he (j : 'I_k) :
    exists Aj : Hom X R^o,
      (forall x, -((A x+b) j)=Aj x-(b j)) /\
      forall x i, G x (ex i) j=F x (ex i) j+Aj (ex i).
  pose Aj := hom_comp (@field_coordinate_functional R k j) (-A).
  have e (x : X) : Aj x=-(A x j).
    rewrite /Aj hom_compE.
    change ((-A) x j=-(A x j)).
    by rewrite -[(-A)]scaleN1r hom_scaleE ffunE scaleN1r.
  exists Aj; split.
  - by move=> x; rewrite e ffunE opprD.
  move=> x i; rewrite /G e hom_addE -[(-A)]scaleN1r hom_scaleE !ffunE scaleN1r.
  by [].
have hAll j : Lp p (Uj v j) /\ forall i, Lp p (E G i j) /\ W i (Uj v j) (E G i j).
  have [Aj [hAj hAjE]] := he j.
  have eU : Uj v j = (fun x => u x j+(Aj x+ - (b j))).
    by apply: funext=> x; rewrite /v !ffunE -hAj ffunE.
  have [hAff hF] := @menne_3_6_affine_ball_weak_data R m a r p (-b j) Aj hm0 hr hp.
  split.
  - rewrite eU; exact: (@total_scalar_lp_add R T mu hm p%:E _ _ (hu j) hAff).
  move=> i.
  have eF : E G i j = (fun x => F x (ex i) j+Aj (ex i)) by apply: funext=> x; exact: hAjE.
  rewrite eU eF.
  split.
  - exact: (@total_scalar_lp_add R T mu hm p%:E _ _ (hWeak i j).1 (hF i).1).
  exact: (@weak_derivative_add R m U hU 1%N (gt_one_coordinate_multiindex i) _ _ _ _
    (hWeak i j).2 (hF i).2).
split; first by move=> j; exact: (hAll j).1.
by move=> i j; exact: (hAll j).2 i.
Qed.

Lemma menne_3_6_shifted_gradient_same_quotient (F : X -> H) (A : H) z h :
  Dq z h (fun x => F x-A)=Dq z h F.
Proof.
apply: funext=> x.
have e : F (z+x)-A-(F x-A)=F (z+x)-F x by rewrite opprB addrA subrK.
by rewrite e.
Qed.
End AffineGradientCoordinates.
