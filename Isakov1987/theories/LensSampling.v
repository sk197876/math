(** Isakov (1987), Lemma 1, pp. 283–284 of the English translation.
    Use the compact unit sphere to fix a sampling radius and a bound,
    then select points outside the exceptional set in the lens. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities EuclideanCoordinateTopology UnitSphereSpace EuclideanLebesgueDimensions
  CoveringFamilyUP MetricClosedBalls HilbertFormCompactness RealNormUP LinearBasis PolynomialFunctions.
From Isakov1987 Require Import PolynomialLensEvaluations RobustLensSamples UniformSamplingBalls
  SamplingOutsideExceptionalSet MonomialEvaluationRows.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LensSampling.
Variables (R : realType) (n r d : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation C := (R_n R d).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation N := (inner_norm (@euclidean_inner_productP R d)).
Local Notation dot := (@euclidean_inner_product R d).
Local Notation ball := (@metric_open_ball R X).
Local Notation sphere := (@euclidean_unit_sphere_set R n).
Local Notation lens e := (ball (0:X) 1 `&` ball e 1).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation A := {ffun 'I_n -> 'I_r.+1}.
Variable exponent : 'I_d -> A.
Local Notation row := (@isakov_lemma_1_monomial_row R n r d exponent).

Lemma isakov_lemma_1_monomial_row_continuous : continuous (row : X -> Y).
Proof.
apply: euclidean_map_continuous=> j.
have pointwise x : (row x) j = \prod_i x i ^+ (exponent j i) by rewrite /row ffunE.
rewrite (funext pointwise).
have power i a : continuous (fun x : X => (x i ^+ a : R^o)).
  elim: a=> [|a ih].
  - have -> : (fun x : X => (x i ^+ 0 : R^o)) = (fun _ : X => (1:R))
      by apply: funext=> x; rewrite expr0.
    exact: cst_continuous.
  - have -> : (fun x : X => (x i ^+ a.+1 : R^o)) = (fun x : X => x i * x i ^+ a)
      by apply: funext=> x; rewrite exprS.
    move=> x; exact: (@continuousM R X _ _ x (@euclidean_coordinate_continuous R n i x) (ih x)).
have product (s : seq 'I_n) : continuous (fun x : X => \prod_(i <- s) x i ^+ (exponent j i)).
  elim: s=> [|i s ih].
  - have -> : (fun x : X => \prod_(i <- [::]) x i ^+ (exponent j i)) = (fun _ : X => (1:R))
      by apply: funext=> x; rewrite big_nil.
    exact: cst_continuous.
  - have -> : (fun x : X => \prod_(t <- i :: s) x t ^+ (exponent j t)) =
      (fun x : X => x i ^+ (exponent j i) * \prod_(t <- s) x t ^+ (exponent j t))
      by apply: funext=> x; rewrite big_cons.
    move=> x; exact: (@continuousM R X _ _ x (power i _ x) (ih x)).
exact: product.
Qed.

Theorem isakov_lemma_1_lens_sampling :
  injective exponent -> exists q M : R, 0 < q /\ 0 < M /\
    forall e S gamma, sphere e -> 0 <= gamma < q ->
      (L (lens e `\` S) <= gamma%:E * L (lens e))%E ->
      exists points : 'I_d -> X,
        (forall j, (lens e `&` S) (points j)) /\
        forall c B, 0 <= B -> (forall j, `|dot c (row (points j))| <= B) -> N c <= M*B.
Proof.
move=> distinct.
have lower e : sphere e -> lens e !=set0.
  move=> on_sphere.
  change (inner_norm IP e = 1) in on_sphere.
  have half0 : 0 <= (2:R)^-1 by rewrite invr_ge0 ler0n.
  have half_lt : (2:R)^-1 < 1 by rewrite invf_lt1 ?ltr1n.
  have dist : e-(2:R)^-1 *: e = (2:R)^-1 *: e.
    rewrite -{1}(scale1r e) -scalerBl; congr (_ *: _).
    have twice : (2:R)^-1*2 = 1 by rewrite mulVf ?pnatr_eq0.
    rewrite mulr_natr mulr2n in twice; lra.
  exists ((2:R)^-1 *: e : X); split.
  - change (mdist (0:X) ((2:R)^-1 *: e : X) < 1).
    by rewrite inner_metric_distanceE sub0r inner_normN inner_normZ ger0_norm // on_sphere mulr1.
  - change (mdist e ((2:R)^-1 *: e : X) < 1).
    by rewrite inner_metric_distanceE dist inner_normZ ger0_norm // on_sphere mulr1.
have robust e : sphere e -> exists (p : 'I_d -> X) (rho M : R), 0 < rho /\ 0 < M /\
    (forall i j, ball e rho i -> ball (p j) rho `<=` lens i) /\
    forall ys : 'I_d -> X, (forall j, ball (p j) rho (ys j)) ->
      forall c B, 0 <= B -> (forall j, `|dot c (row (ys j))| <= B) -> N c <= M*B.
  move=> ge.
  have [p [inside basis]] := @isakov_lemma_1_polynomial_lens_evaluations R n d (lens e) row
    (openI (metric_open_ball_open _ _) (metric_open_ball_open _ _)) (lower e ge)
    (@isakov_lemma_1_monomial_row_polynomial R n r d exponent)
    (@isakov_lemma_1_monomial_row_separation R n r d exponent distinct).
  have [rho [M estimates]] := @isakov_lemma_1_robust_lens_samples R n d row e p
    isakov_lemma_1_monomial_row_continuous inside basis.
  by exists p, rho, M.
have choices e : exists data : ('I_d -> X) * R * R,
    sphere e -> 0 < data.1.2 /\ 0 < data.2 /\
    (forall i j, ball e data.1.2 i -> ball (data.1.1 j) data.1.2 `<=` lens i) /\
    forall ys : 'I_d -> X, (forall j, ball (data.1.1 j) data.1.2 (ys j)) ->
      forall c B, 0 <= B -> (forall j, `|dot c (row (ys j))| <= B) -> N c <= data.2*B.
  case: (pselect (sphere e))=> se.
  - by have [p [rho [M estimates]]] := robust e se; exists (p, rho, M).
  - by exists ((fun _ => 0%R), 1, 1).
have [data local] := choice choices.
pose rho e := (data e).1.2.
pose bound e := (data e).2.
pose points e := (data e).1.1.
pose U e := ball e (rho e).
have cover e : sphere e -> open (U e) /\ U e e /\ 0 < rho e /\ 0 < bound e.
  move=> se; have [positive [large _]] := local e se.
  split; first exact: metric_open_ball_open.
  have centre : U e e by change (mdist e e < rho e); rewrite mdistxx.
  by split.
have [radius [M [radius0 [M0 uniform]]]] := @isakov_lemma_1_uniform_sampling_balls R n d sphere
  (fun e => lens e) row U points rho bound (@euclidean_unit_sphere_compact R n) cover
  (fun e i j se => (local e se).2.2.1 i j) (fun e se => (local e se).2.2.2).
exists (radius^+n), M; split; first by rewrite exprn_gt0.
split=> // e S gamma se /andP[gamma0 gamma_small] exceptional.
have [centres [inside estimate]] := uniform e se.
have [samples at_samples] := @isakov_lemma_1_sample_outside_exceptional_set R n d e centres S radius gamma
  radius0 gamma0 gamma_small inside exceptional.
exists samples; split.
- move=> j; have [in_ball in_S] := at_samples j.
  by split=> //; exact: inside j _ in_ball.
- exact: estimate samples (fun j => (at_samples j).1).
Qed.

End LensSampling.
