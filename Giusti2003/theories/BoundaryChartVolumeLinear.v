(** Giusti (2003), (10.10) and the regular-boundary proof of
    Theorem 10.13. The differentiated coefficient contribution
    in the flattened equation is linear in the weak gradient.
    Its size and variation are bounded by the coordinate partials
    of the transformed coefficients. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanCoordinateMetric EuclideanCubeRadius EuclideanCoordinateTopology
  FiniteCoordinates RegularityHomColumns InnerNorm Hom EllipticSymbolOperator.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartVolumeLinear.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation I := [the finType of ('I_m * 'I_m * 'I_k)%type].
Local Notation e := (@coordinate_basis R m).
Local Notation entry F q := (F (e q.1.2) q.2).
Variable d : 'I_k -> I -> R.
Local Definition lower_order_value (F : H) : Y :=
  [ffun j => \sum_(q : I) d j q * entry F q].

Local Lemma lower_order_linear : linear lower_order_value.
Proof.
move=> a F G; apply/ffunP=> j.
rewrite /lower_order_value !ffunE.
rewrite scalar_scaleE mulr_sumr -big_split.
apply: eq_bigr=> q _.
rewrite hom_addE hom_scaleE !ffunE !scalar_scaleE mulrDr.
change (d j q*(a*entry F q)+d j q*entry G q = a*(d j q*entry F q)+d j q*entry G q).
ring.
Qed.

Definition giusti_10_13_chart_volume_linear : Hom H Y :=
  @HomMap R H Y lower_order_value (introT (asboolP _) lower_order_linear).

Theorem giusti_10_13_chart_volume_linearE (F : H) j :
  giusti_10_13_chart_volume_linear F j = \sum_(q : I) d j q * entry F q.
Proof. by rewrite /giusti_10_13_chart_volume_linear /lower_order_value ffunE. Qed.

Theorem giusti_10_13_chart_volume_linear_bound (L : R) (F : H) :
  0 <= L -> (forall j q, Num.norm (d j q) <= L) ->
  NY (giusti_10_13_chart_volume_linear F) <= ((m * m * k)%N)%:R*Num.sqrt k%:R*L*NH F.
Proof.
move=> hL hD.
have hF := inner_norm_nonnegative hH F.
pose c := L*NH F.
have hc : 0 <= c := mulr_ge0 hL hF.
pose B := ((m * m * k)%N)%:R*c.
have hB : 0 <= B := mulr_ge0 (ler0n R _) hc.
have hC j : Num.norm (giusti_10_13_chart_volume_linear F j) <= B.
  rewrite giusti_10_13_chart_volume_linearE.
  apply: le_trans (ler_norm_sum _ _ _) _.
  have e0 : B = \sum_(q : I) c by rewrite /B sumr_const !card_prod !card_ord mulr_natl.
  rewrite e0; apply: ler_sum=> q _.
  have hp := le_trans (@euclidean_coordinate_norm_bound R k q.2 (F (e q.1.2)))
    (@regularity_hom_column_le_norm R m k F q.1.2).
  rewrite normrM; exact: ler_pM (normr_ge0 _) (normr_ge0 _) (hD j q) hp.
apply: le_trans (@euclidean_coordinate_cube_norm_bound R k _ B hB hC) _.
have e0 : Num.sqrt k%:R*B = ((m * m * k)%N)%:R*Num.sqrt k%:R*L*NH F by rewrite /B /c; ring.
by rewrite e0.
Qed.
End BoundaryChartVolumeLinear.

Theorem giusti_10_13_chart_volume_linear_difference (R : realType) (m k : nat)
    (d d0 : 'I_k -> [the finType of ('I_m * 'I_m * 'I_k)%type] -> R)
    (F : Hom (R_n R m) (R_n R k)) :
  @giusti_10_13_chart_volume_linear R m k d F - @giusti_10_13_chart_volume_linear R m k d0 F =
    @giusti_10_13_chart_volume_linear R m k (fun j q => d j q-d0 j q) F.
Proof.
apply/ffunP=> j.
have e (p q : R_n R k) : (p-q) j = p j-q j by rewrite !ffunE.
rewrite e !giusti_10_13_chart_volume_linearE -sumrB.
by apply: eq_bigr=> q _; ring.
Qed.
