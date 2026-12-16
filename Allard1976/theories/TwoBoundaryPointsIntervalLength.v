(** Allard and Almgren (1976), proof of 3(1), p. 89. Unit
    speed coordinates identify the Hausdorff length on the
    supporting line with Lebesgue length. If a region of
    constant multiplicity contains an interval outside the
    compact weight support, its multiplicity is zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Hom InnerNormInequalities RealMetricBackground HausdorffMeasure HausdorffIsometricEmbedding RealHausdorffLebesgue
  LebesgueScalarMeasure EuclideanLebesgueBoxes MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureSupport RadonSupport.
From Allard Require Import AllardGrassmann AllardVarifolds.
From Allard1976 Require Import TwoBoundaryPointsIntervals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsIntervalLength.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation Y := (real_line_metric R).
Local Notation H := (@hausdorff_measure R X 1).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation GB := (grassmann_bundle R n 1).
Variables (T : projection_grassmann R n 1) (b : X) (e : E).
Local Notation P := (set_val T : Hom E E).
Local Notation L := [set x : X | P (x-b) = x-b].
Local Notation q := (fun x : X => (dot (x-b) e : Y)).
Local Notation f := (fun t : Y => (b+t*:e : X)).
Hypothesis unit_e : N e = 1.
Hypothesis projector : forall y, P y = dot y e *: e.

Lemma allard_almgren_3_1_line_length (A : set Y) : H (f @` A) = Leb A.
Proof.
have [inverse_l _] := @allard_almgren_3_1_line_parameter R n T b e unit_e projector.
have distance t s : mdist (f t) (f s) = mdist t s.
  rewrite inner_metric_distanceE real_line_metric_distanceE opprD addrACA subrr add0r.
  by rewrite -scalerBl inner_normZ unit_e mulr1.
rewrite (@hausdorff_isometric_embedding_invariance R Y X f q inverse_l distance).
exact: real_hausdorff_measure_one_lebesgue.
Qed.

Lemma allard_almgren_3_1_outer_interval_zero (V : set GB -> \bar R) (I : set Y) (r d a c : R) :
  is_varifold V -> (forall x, measure_support (varifold_weight V) x -> N (x-b) <= r) ->
  0 <= d -> a < c -> (forall t : Y, a < t < c -> I t /\ r < `|t|) ->
  (forall A : set X, A `<=` q @^-1` I -> varifold_weight V A = (d%:E * H (L `&` A))%E) -> d = 0.
Proof.
move=> is_V support_bound d0 ac outside constant.
have [measure_mu radon_mu] := allard_3_1 is_V.
have [inverse_l on_line] := @allard_almgren_3_1_line_parameter R n T b e unit_e projector.
pose J := [set t : Y | a < t < c].
pose A := f @` J.
have inside : A `<=` q @^-1` I.
  by move=> x [t Jt <-]; rewrite /preimage /mkset inverse_l; exact: (outside t Jt).1.
have align : A `<=` L.
  by move=> x [t _ <-]; apply: (on_line (f t)).2; rewrite inverse_l.
have null : varifold_weight V A = 0%E.
  apply: (measure_null_subset measure_mu _ (radon_support_complement_null measure_mu radon_mu)).
  move=> x [t Jt <-] supported.
  have size := inner_cauchy IP (f t-b) e.
  change (is_true (`|q (f t)| <= N (f t-b)*N e)) in size.
  rewrite inverse_l unit_e mulr1 in size.
  by move: (lt_le_trans (outside t Jt).2 (le_trans size (support_bound _ supported))); rewrite ltxx.
have volume : H (L `&` A) = (c-a)%:E.
  rewrite (setIidr align) /A allard_almgren_3_1_line_length.
  exact: (lebesgue_scalar_open_interval (ltW ac)).
have eq := constant A inside.
rewrite volume -EFinM null in eq.
have product := EFin_inj eq.
have near0 : c-a != 0 by rewrite subr_eq0 (gt_eqF ac).
by apply/eqP; move: (esym product)=> /eqP; rewrite mulf_eq0 (negPf near0) orbF.
Qed.

End TwoBoundaryPointsIntervalLength.
