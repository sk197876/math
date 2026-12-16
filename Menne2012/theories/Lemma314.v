(** Menne (2012), Lemma 3.14(1)–(4), pp. 16–17. The constants and
    estimates are those of Menne (2010), 3.15 at the origin. Its proof
    identifies the fibres X_1 and X_2 and proves that their complement
    in the base ball is Lebesgue null. The fibre density requirement
    then gives the Lipschitz and tangent conclusions for the given f. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions LipschitzUP.
From Allard Require Import AllardGrassmann AllardCompactnessStatement AllardLocalVarifolds AllardLocalFirstVariation.
From Menne2010 Require Import ApproximationStatement MultilayerStatements.
From Menne2012 Require Import Lemma57Statement Lemma314Statement Approximation315Function
  Approximation315 Lemma314HeightTransfer.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem menne2012_3_14_of_canonical_fibres (R : realType) :
  menne_3_15_canonical_fibres R -> menne2012_3_14_statement R.
Proof.
move=> canonical m k Q gamma L M delta1 delta2 delta3 delta4 delta5
  m0 k0 Q0 gamma0 iso L0 M1 d1 d2 d3 d4 d5 d5_small.
have [Gamma6 [_ at_margins]] := canonical m m0.
have [lambda4 [_ at_parameters]] := at_margins delta2 delta4 d2 d4.
have [epsilon [epsilon0 at_cylinder]] := at_parameters k Q gamma L M delta1 delta3 delta5
  k0 Q0 gamma0 iso L0 M1 d1 d3 d5 d5_small.
exists epsilon; split=> // r h T p q V delta f.
move=> [[_ _ _ r0 h0] [margin projections] [integral_V bounded_V] [mass_lower mass_upper boundary mass_U] small]
  requirement.
have [Lf [null_N [_ [_ results]]]] := at_cylinder 0 r h T p q V delta r0 h0 projections margin
  integral_V bounded_V mass_lower mass_upper boundary mass_U small.
have [meas_Y [lip_info [height_info [_ [near_info [_ [_ tangents]]]]]]] := results.
have [_ least_f Lf_L] := lip_info.
have [borel_A borel_B height _] := height_info.
have [_ _ graph] := near_info.
pose C := menne_cylinder T 0 r h.
pose U := menne_ball_union C (2*r).
pose mu := local_varifold_weight V.
pose variation := @allard_local_total_first_variation R (m+k) m U V.
pose B := menne_3_15_bad_set mu variation (menne_local_tilt T V) C r delta.
pose A := C `\` B.
pose H := menne_3_15_H mu variation (menne_local_tilt T V) C r epsilon delta5.
pose Y := menne_3_15_Y mu p A Q 0 r.
pose X1 := menne2012_X1 mu p A r Q.
pose f315 := menne_3_15_f mu p q A Q.
have [_ lip] := least_metric_lipschitz_bound least_f.
have lip_L : menne2012_lipschitz_bound Y f315 L.
  move=> x y Xx Yy; apply: le_trans (lip x y Xx Yy) _.
  exact: (@ler_wpM2r R _ (mdist_ge0 x y) _ _ Lf_L).
have [lip_f tangent_f] :
    menne2012_lipschitz_bound X1 f L /\ menne2012_tangent_property mu p q X1 f.
  apply: (@menne2012_3_14_lipschitz_tangent_of_canonical_fibres R m k Q T p q projections mu A H r L f
    requirement lip_L graph).
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono (@euclidean_lebesgue_is_measure R m) _
    ((measure_almost_everywhere_on_implication _ _ _).1 tangents)).
  move=> y at_y Yy.
  have [values [linear [model tangent _ _]]] := at_y Yy.
  by exists values, linear.
split=> //.
- by move: null_N; rewrite (@menne2012_3_14_exceptional_set R m k Q p U A V r).
- split=> // z Az supported positive.
  have q0 : q 0 = 0 by rewrite -hom_as_linearE linear0.
  by move: (height z Az supported positive); rewrite q0 subr0.
Qed.

Theorem menne2012_3_14 (R : realType) : menne2012_3_14_statement R.
Proof. exact: (@menne2012_3_14_of_canonical_fibres R (menne_3_15_with_canonical_fibres R)). Qed.
