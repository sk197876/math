(** Federer (1969), 4.3.4, p. 441: add the two half-interval
    contractions. Their common endpoint has zero Lebesgue measure
    for the top-degree integration in the definition of 4.3.1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  NormOpenDomainLaws AlternatingForms AlternatingPairing PairingLinear
  CurrentSpaces CurrentCoefficientNorms EuclideanLebesgueDimensions
  FlatCurrentsUP MetricClosedBalls MapSliceBallForm MapSliceTopAction
  CompactSummableFieldSealed CompactSummableFieldLaws ExteriorGrading
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality
  MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  SliceScalarTrapezoidMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceScalarHalfBalls.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation Y := (R_n R 1).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (fun _ : Y => True).
Local Notation hFull := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation C := (@current_space R h2 1 Full hFull 1%N).
Local Notation p := (@euclidean_one_project R).
Local Notation e := (@euclidean_one_embed R).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).
Local Notation VN := (@current_vector_mass R h2 1 1).
Local Notation hVN := (@current_vector_mass_real_norm R h2 1 1).
Local Notation raw := (@compact_summable_field_value R YT (exterior_power Y 1) VN hVN Leb hLeb).
Local Notation B y r := (@metric_closed_ball R [the metricType R of YT] y r).
Local Notation phi c r := (@map_slice_ball_form R h2 1 (e c) r).
Local Notation Action := (@map_slice_top_action R h2 1).

(** Source for [slice_scalar_half_ball_action]: the addition of the
    two half-ball actions in Federer 4.3.4, p. 441. The algebra of
    Lebesgue integrals removes the common endpoint. *)
Lemma slice_scalar_half_ball_action (Q : C)
    (hQ : @is_flat_current R h2 1 1 Full hFull Q) r h (hh : 0 < h) :
  Action Q (phi r h) =
  Action Q (phi (r-h/2) (h/2)) + Action Q (phi (r+h/2) (h/2)).
Proof.
have [f hf] := @map_slice_top_density_exists R h2 1 Q hQ.
have hI c s := @map_slice_top_action_integral R h2 1 Q (phi c s) f
  (map_slice_ball_form_baire h2 _ _) hf.
have hLeft := hI (r-h/2) (h/2).
have hRight := hI (r+h/2) (h/2).
have hSum := @real_total_integral_add R YT Leb hLeb _ _ _ _ hLeft hRight.
have hGood : measure_almost_everywhere Leb (~` [set y : Y | p y = r]).
  by rewrite /measure_almost_everywhere setCK slice_scalar_line_atom_null.
have hEq y : p y <> r ->
    phi r h y = phi (r-h/2) (h/2) y + phi (r+h/2) (h/2) y.
  move=> hy.
  have hL : B (e (r-h/2)) (h/2) y <-> (r-h <= p y <= r)%R.
    rewrite slice_scalar_line_ball.
    have hEnds : r-h/2-h/2=r-h /\ r-h/2+h/2=r by split; lra.
    by rewrite hEnds.1 hEnds.2.
  have hR : B (e (r+h/2)) (h/2) y <-> (r <= p y <= r+h)%R.
    rewrite slice_scalar_line_ball.
    have hEnds : r+h/2-h/2=r /\ r+h/2+h/2=r+h by split; lra.
    by rewrite hEnds.1 hEnds.2.
  have hUnion : B (e r) h y <-> B (e (r-h/2)) (h/2) y \/ B (e (r+h/2)) (h/2) y.
    rewrite slice_scalar_line_ball hL hR; split.
      move=> /andP [hl hu]; case: (leP (p y) r)=> hry.
        by left; apply/andP; split.
      by right; apply/andP; split=> //; exact: ltW.
    by move=> [/andP [hl hu]|/andP [hl hu]]; apply/andP; split; lra.
  have hDisjoint : B (e (r-h/2)) (h/2) y -> B (e (r+h/2)) (h/2) y -> False.
    move/hL=> /andP [_ hl]; move/hR=> /andP [hr _].
    by apply: hy; apply/eqP; rewrite eq_le hl hr.
  rewrite /map_slice_ball_form.
  case: (pselect (B (e r) h y))=> hMid;
  case: (pselect (B (e (r-h/2)) (h/2) y))=> hL1;
  case: (pselect (B (e (r+h/2)) (h/2) y))=> hR1.
  - by case: (hDisjoint hL1 hR1).
  - by rewrite addr0.
  - by rewrite add0r.
  - case: (hUnion.1 hMid)=> [hHalf | hHalf].
    + exact: False_rect _ (hL1 hHalf).
    + exact: False_rect _ (hR1 hHalf).
  - exact: False_rect _ (hMid (hUnion.2 (or_introl hL1))).
  - exact: False_rect _ (hMid (hUnion.2 (or_introl hL1))).
  - exact: False_rect _ (hMid (hUnion.2 (or_intror hR1))).
  - by rewrite addr0.
have hAE : measure_almost_equal Leb
    (real_total_integrand (fun y : YT =>
      pairing (raw f y) (phi (r-h/2) (h/2) y) + pairing (raw f y) (phi (r+h/2) (h/2) y)))
    (real_total_integrand (fun y : YT => pairing (raw f y) (phi r h y))).
  apply: (measure_almost_everywhere_mono hLeb _ hGood)=> y hy.
  exists (pairing (raw f y) (phi r h y))%:E; rewrite !real_total_integrand_graph.
  by rewrite (hEq y hy) -!pairing_rightE linearD.
have hSame := measure_integral_almost_equal hLeb hSum hAE.
exact: (EFin_inj (measure_integral_unique (hI r h) hSame)).
Qed.
End SliceScalarHalfBalls.
