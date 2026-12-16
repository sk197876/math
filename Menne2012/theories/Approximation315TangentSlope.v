(** Menne (2010), proof of Lemma 3.15(7)(c)(d), p. 399.
    Match the tangent above each full base point with its affine
    sheet. Allard 8.9(5) compares each sheet derivative with the
    tangent gap. Every sheet is represented by a point of H. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HomSpaceTopology EuclideanHomOperator RealNormUP PartialFunctionUP TangentConeUP
  GrassmannSubspaces.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardGrassmannSubspaces.
From Menne2010 Require Import MultiplePoints AffineMultiplePoints AffineMetricSlope
  AffineSheetTangent Approximation315AffineSlope ApproximationStatement.
From Menne2012 Require Import Approximation315SheetGap Approximation315Function.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentSlope.
Variables (R : realType) (n m Q : nat).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation E := (R_n R (n+m)).
Local Notation F := (R_n R n).
Local Notation G := (R_n R m).
Local Notation GP := (projection_grassmann R (n+m) n).
Local Notation P S := (set_val S : Hom E E).
Local Notation op := (@euclidean_operator_norm R (n+m) (n+m)).
Variables (T : GP) (p : Hom E F) (q : Hom E G).
Hypothesis projections : menne_3_14_projections T p q.
Variable tangent : partial_function X GP.
Variables (H : set X) (y : Y) (values : 'I_Q -> Z) (linear : 'I_Q -> Hom F G).
Local Notation f := (menne_affine_multiple_point values linear).
Local Notation slope := (menne_affine_metric_slope values linear (0 : F)).
Local Notation gap S := (op (P S-P T)).
Variable L : R.

Theorem menne_3_15_7_cd_at :
  (0 < Q)%N -> 0 <= L -> (slope <= L%:E)%E ->
  menne_equal_base_linear_parts values linear ->
  (forall i, exists x, H x /\ p x = y /\ q x = values i) ->
  (forall x, H x -> p x = y -> menne_qpoint_support (f 0) (q x : Z)) ->
  (forall x, H x -> p x = y -> exists S : GP,
    partial_function_graph tangent x S /\
    [set (p z, q z) | z in range (P S)] =
      norm_tangent_cone (@menne_join_norm R n m)
        (menne_qvalued_graph setT (fun z => f (z-y))) (y, q x)) ->
  exists s maximum : R,
    0 <= s /\ slope = s%:E /\
    (forall x S, H x -> p x = y -> partial_function_graph tangent x S -> gap S <= s) /\
    (exists x S, H x /\ p x = y /\ partial_function_graph tangent x S /\ maximum = (gap S)^+2) /\
    (forall x S, H x -> p x = y -> partial_function_graph tangent x S -> (gap S)^+2 <= maximum) /\
    s^+2 <= Q%:R*(1+L^+2)*maximum.
Proof.
move=> Q0 L0 sL strong each atom all_tangents.
have join_injective z w : (p z, q z) = (p w, q w) -> z = w.
  by move=> [same_p same_q]; exact: (menne_fibre_injective projections same_p same_q).
have sheet_graph (S : GP) i :
    [set (p z, q z) | z in range (P S)] =
      norm_tangent_cone (@menne_join_norm R n m)
        (menne_qvalued_graph setT (fun z => f (z-y))) (y, values i) ->
    forall x, P S x = x <-> q x = linear i (p x).
  move=> law x.
  have sheet := @menne_3_15_affine_sheet_tangent R n m Q values linear y strong i.
  have law' : [set (p z, q z) | z in range (P S)] = [set z : F*G | z.2 = linear i z.1].
    by rewrite law sheet.
  have idem := orthogonal_projector_idempotent (projection_grassmannP S).
  split.
  - move=> fixed.
    have pair : ([set (p z, q z) | z in range (P S)]) (p x,q x).
      by exists x; [exists x |].
    by rewrite law' in pair; exact: pair.
  - move=> pair.
    have member : ([set (p z, q z) | z in range (P S)]) (p x,q x) by rewrite law'.
    have [w [v _ vw] equal] := member.
    have wx : w = x := @join_injective w x equal.
    by rewrite -wx -vw idem.
have select_sheet i : exists (z : X * GP),
    H z.1 /\ p z.1 = y /\ q z.1 = values i /\ partial_function_graph tangent z.1 z.2 /\
    (forall x, P z.2 x = x <-> q x = linear i (p x)).
  have [x [Hx [p_x q_x]]] := each i.
  have [S [Sx law]] := @all_tangents x Hx p_x.
  exists (x,S); split=> //=; split=> //; split=> //; split=> //.
  by apply: (@sheet_graph S i); rewrite -q_x.
have [z paired] := choice select_sheet.
pose d i := gap ((z i).2).
have support_tuple : f 0 = menne_qpoint_of_tuple [tuple values i | i < Q].
  congr menne_qpoint_of_tuple; apply: eq_from_tnth=> i.
  by rewrite !tnth_mktuple linear0 addr0.
have cover x S : H x -> p x = y -> partial_function_graph tangent x S ->
    exists i, gap S = d i.
  move=> Hx p_x Sx.
  have hx := @atom x Hx p_x.
  rewrite support_tuple in hx.
  have /menne_qpoint_supportE/tnthP [i vi] := hx.
  have q_x : q x = values i by move: vi; rewrite tnth_mktuple=> ->.
  have [S' [Sz law]] := @all_tangents x Hx p_x.
  have S_E := partial_function_single_valued Sx Sz.
  have S_graph : forall w, P S w = w <-> q w = linear i (p w).
    by rewrite S_E; apply: sheet_graph; rewrite -q_x.
  have Z_graph := (paired i).2.2.2.2.
  have plane_eq : P S = P (z i).2.
    have hS := projection_grassmannP S.
    have hZ := projection_grassmannP (z i).2.
    have image_E (A : GP) w : (exists v, P A v = w) <-> P A w = w.
      have idem_A := orthogonal_projector_idempotent (projection_grassmannP A).
      split; first by move=> [v <-]; exact: (idem_A v).
      by move=> hw; exists w.
    have image_eq : orthogonal_projector_image hS = orthogonal_projector_image hZ.
      apply: grassmann_ext=> w.
      by rewrite (orthogonal_projector_imageE hS) (orthogonal_projector_imageE hZ)
        !image_E S_graph Z_graph.
    apply: (etrans (esym (grassmann_projection_image hS))).
    by rewrite image_eq; exact: grassmann_projection_image.
  by exists i; rewrite /d plane_eq.
have d0 i : 0 <= d i by exact: hom_operator_norm_nonnegative.
have gaps i : d i <= euclidean_operator_norm (linear i) /\
    (euclidean_operator_norm (linear i))^+2 <=
      (1+(euclidean_operator_norm (linear i))^+2)*(d i)^+2.
  have h := @menne_3_15_sheet_projection_gap R n m T (z i).2 p q (linear i)
    projections (paired i).2.2.2.2.
  have order_gap : op (P T-P (z i).2) = d i :=
    real_seminorm_subtract (@euclidean_operator_norm_is_norm R (n+m) (n+m)).1 _ _.
  by rewrite order_gap in h.
have [s [s0 [s_E [pointwise bound]]]] :=
  @menne_3_15_affine_slope_gap R n m Q values linear L d L0 sL
    (fun i => ltac:(by rewrite d0 (gaps i).1)) (fun i => (gaps i).2).
pose h i := (d i)^+2.
have [i _ hi] := @real_arg_maxP R _ (Ordinal Q0) predT h isT (fun j _ => num_real _).
have maximumE : (\big[Num.max/0]_j (d j)^+2) = h i.
  apply/eqP; rewrite eq_le (le_bigmax _ _ i) andbT.
  apply/bigmax_leP; split; first exact: sqr_ge0.
  by move=> j _; exact: hi j isT.
exists s, (h i); split=> //; split=> //; split.
- move=> x S Hx p_x Sx.
  by have [j ->] := @cover x S Hx p_x Sx; exact: pointwise.
- split.
  + exists (z i).1, (z i).2; have [Hz [pz [_ [Sz _]]]] := paired i.
    by split=> //; split=> //; split.
  + split; last by rewrite -maximumE.
    move=> x S Hx p_x Sx.
    by have [j ->] := @cover x S Hx p_x Sx; exact: hi j isT.
Qed.

End TangentSlope.
