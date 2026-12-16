(** Allard and Almgren (1976), Lemma 3(1), pp. 88–89, in Euclidean
    space. A nonzero compactly supported one-dimensional varifold
    with locally bounded first variation has at least two boundary
    points. If only two are possible, its weight is a positive
    multiple of length on their connecting segment. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  InnerNormalization Bilinear Hom MetricClosedBalls RealMetricBackground MetricPairDistance TopologicalProductMaps
  CompactMaximum HausdorffMeasure MeasureBasic MeasurePushforward MeasureSupport RadonMeasureUP RadonSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional.
From Allard1976 Require Import TwoBoundaryPointsLine TwoBoundaryPointsCarrier TwoBoundaryPointsIntervals
  TwoBoundaryPointsMinimum TwoBoundaryPointsSegmentWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsSegment.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (real_line_metric R).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation G := (projection_grassmann R n 1).
Local Notation H := (@hausdorff_measure R X 1).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Local Notation nu := (total_first_variation V).
Local Notation S := (measure_support mu).
Local Notation boundary := (measure_support nu).
Hypotheses (is_V : is_varifold V) (radon_nu : is_radon_measure nu)
  (compact_S : compact S) (nonzero : V setT <> 0%E).

Theorem allard_almgren_3_1_a_euclidean :
  exists b c : X, [ /\ boundary b, boundary c & b != c ].
Proof.
have not_single x : ~ (boundary `<=` [set x]).
  move=> sub; apply: nonzero.
  exact: (@allard_almgren_3_1_no_single_boundary_point R n V x is_V radon_nu compact_S sub).
have nonempty : boundary !=set0.
  apply: contrapT=> empty; apply: (not_single (0 : X))=> x supported.
  by exfalso; apply: empty; exists x.
have [b boundary_b] := nonempty.
have [c [boundary_c different]] : exists c, boundary c /\ b != c.
  apply: contrapT=> no_second; apply: (not_single b)=> c boundary_c.
  case: (eqVneq b c)=> [<- //|different].
  exfalso; apply: no_second.
  by exists c.
by exists b, c.
Qed.

Theorem allard_almgren_3_1_b_euclidean (b c : X) :
  b != c -> boundary `<=` [set b; c] ->
  exists (d : R) (T : G),
    [ /\ 0 < d, (set_val T : Hom E E) (c-b) = c-b &
      forall A : set GB,
        V A = (d%:E * H ([set (b+t*:(c-b) : X)%R | t in [set t : R | (0 < t < 1)%R]] `&`
          (fun x : X => ((x,T) : GB)) @^-1` A))%E ].
Proof.
move=> different support_nu.
have [measure_mu radon_mu] := allard_3_1 is_V.
have nonempty_S : S !=set0.
  apply: contrapT=> empty; apply: nonzero.
  have null := radon_support_complement_null measure_mu radon_mu.
  have complement : (~` S) = setT.
    apply/seteqP; split; first by move=> x _.
    move=> x _ Sx; apply: empty; by exists x.
  by move: null; rewrite complement /varifold_weight /measure_pushforward preimage_setT.
have distance_continuous : continuous (fun x : X => (mdist b x : Y)).
  have pairs : continuous (fun x : X => (b,x)).
    apply: topological_pair_continuous; first exact: cst_continuous.
    by move=> x.
  move=> x; exact (continuous_comp (pairs x) (@metric_pair_distance_continuous R X (b,x))).
have [a [Sa max_distance]] := continuous_compact_maximum nonempty_S compact_S distance_continuous.
pose r := mdist b a.
have r0 : 0 <= r := mdist_ge0 _ _.
have bounded x : S x -> N (x-b) <= r.
  by move=> Sx; rewrite -inner_metric_distanceE (metric_sym x b); exact: max_distance.
have square0 : 0 <= r^+2 by rewrite exprn_ge0.
pose D := (1/4)/4/(1+r^+2).
have denominator0 : 0 < 1+r^+2 by lra.
have D0 : 0 < D by rewrite /D !divr_gt0 ?ltr01 ?ltr0n.
have scaled : D*(1+r^+2) = (1/4)/4.
  by rewrite /D divfK ?gt_eqF.
have threshold : 4*D*r^+2 <= 1/4.
  have below : r^+2 <= 1+r^+2 by rewrite lerDr ler01.
  have less : D*r^+2 <= D*(1+r^+2) := @ler_wpM2l R D (ltW D0) _ _ below.
  move: (@ler_wpM2l R 4 (ler0n R 4) _ _ less); rewrite scaled mulrA.
  have quarter : (4*((1/4)/4) : R) = 1/4 by rewrite mulrC divfK ?gt_eqF ?ltr0n.
  by rewrite quarter.
have [u [T [_ [fixed_c _]]]] := @allard_almgren_3_1_unit_boundary_direction R n b c different.
pose P := (set_val T : Hom E E).
have boundary_line x : boundary x -> P (x-b) = x-b.
  move=> bx; have [->|->] := support_nu x bx; last exact: fixed_c.
  by rewrite subrr linear0.
have concentrated := @allard_almgren_3_1_concentration_on_line R n T D r b V D0 r0 threshold
  is_V radon_nu compact_S bounded boundary_line.
have displacement : (c-b : E) != 0 by rewrite subr_eq0 eq_sym.
pose e := inner_normalize IP (c-b).
have unit_e : N e = 1 := inner_normalize_norm IP displacement.
have fixed_e : P e = e.
  by rewrite /e /inner_normalize -(hom_as_linearE P) linearZ hom_as_linearE fixed_c.
have projector := @allard_almgren_3_1_unit_line_projector R n T e unit_e fixed_e.
have direction : N (c-b) *: e = c-b := inner_normalizeK IP displacement.
have h_E : dot (c-b) e = N (c-b).
  have agreement := congr1 (fun z : E => dot z e) direction.
  change (dot (N (c-b)*:e) e = dot (c-b) e) in agreement.
  have pair : dot e e = 1 := inner_normalize_square IP displacement.
  rewrite (bilZl (inner_bilinear IP)) pair in agreement.
  change (N (c-b) * 1 = dot (c-b) e) in agreement.
  by rewrite mulr1 in agreement; exact: esym agreement.
have h0 : 0 < dot (c-b) e by rewrite h_E inner_norm_gt0.
have norm0 : 0 < N (c-b) by rewrite -h_E.
have [d [d0 measure_segment]] := @allard_almgren_3_1_segment_weight R n T V b c e r is_V radon_nu
  nonzero r0 bounded support_nu concentrated unit_e projector fixed_c h0.
have [cancel_q on_line] := @allard_almgren_3_1_line_parameter R n T b e unit_e projector.
have same_segment :
    [set x : X | P (x-b) = x-b] `&` [set x : X | 0 < dot (x-b) e < dot (c-b) e]
    = [set (b+t*:(c-b) : X) | t in [set t : R | 0 < t < 1]].
  apply/seteqP; split=> x.
  - move=> [fixed_x /andP[x0 xh]].
    have image_x := (on_line x).1 fixed_x.
    exists (dot (x-b) e / N (c-b)).
    + apply/andP; split; first by rewrite divr_gt0 // -h_E.
      by rewrite ltr_pdivrMr ?mul1r -h_E.
    + rewrite -{2}direction scalerA (divfK (lt0r_neq0 norm0)).
      exact: image_x.
  - move=> [t /andP[t0 t1] <-].
    have scaled_t : (t*:(c-b) : E) = (t*N (c-b))*:e by rewrite -scalerA direction.
    rewrite scaled_t.
    split.
    + exact: (on_line _).2 (congr1 (fun s : Y => (b+s*:e : X)) (cancel_q (t*N (c-b)))).
    + have parameter : dot (b+(t*N (c-b))*:e-b) e = t*N (c-b) := cancel_q (t*N (c-b)).
      rewrite /mkset parameter h_E; apply/andP; split.
      * exact: mulr_gt0 t0 norm0.
      * have bound : t*N (c-b) < 1*N (c-b) by rewrite (ltr_pM2r norm0).
        by move: bound; rewrite mul1r.
exists d, T; split=> // A.
by rewrite measure_segment -same_segment.
Qed.

End TwoBoundaryPointsSegment.
