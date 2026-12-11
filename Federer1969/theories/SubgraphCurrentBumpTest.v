(** Federer (1969), 4.5.9, p. 482: supplied proof detail for "f is L^n
    almost determined by T".  The hypothesis T = E^n restricted f
    (4.1.7, p. 358) presupposes that f is L^n locally summable.  In the
    formal hypothesis (the integrals of <e_1 ^ ... ^ e_n, phi> f exist
    for phi in D^n(R^n)) this is recovered by testing T on the forms
    phi = u_r Omega, where Omega = DY_1 ^ ... ^ DY_n (4.3.1, p. 437) and
    u_r(x) = u(x / r) is the cutoff of 3.1.13, p. 224, so that
    <e_1 ^ ... ^ e_n, phi(x)> = u_r(x), 0 <= u_r <= 1, u_r = 1 on
    B(0, r) and u_r = 0 off B(0, 2 r).  This file constructs these test
    forms. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct MetricClosedBalls
  NormRegularity NormRegularityLinearMaps NormHigherCurveDerivativeUP
  ContinuousMultilinearUP ContinuousMultilinearSealed NormUnitBumpSealed
  InnerSmoothUnitBump NormScaledUnitBump EuclideanNormClosedBalls
  LinearSubspaceRepresentationUP SmoothCompactSet SmoothFunctionSpaceUP
  SmoothFunctionSupport SmoothTestSubspaces SmoothTestSpaces
  FiniteExteriorPowers ExteriorGrading AlternatingForms AlternatingPairing
  MultivectorDualUP MultivectorDualSealed CurrentCoefficientNorms
  CurrentSpaces MapSliceBallForm SliceRectifiableTopForm
  NormalTopCoefficient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCurrentBumpTest.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation A := (A_m Z R^o n).
Local Notation NA := (@current_form_comass R h2 n n).
Local Notation hNA := (@current_form_comass_real_norm R h2 n n).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation EZ := (@current_smooth_space R h2 n setT hV n).
Local Notation evZ := (@current_smooth_value R h2 n setT hV n).
Local Notation hEZ := (@current_smooth_space_laws R h2 n setT hV n).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation Omega := (map_slice_volume_form h2 n).
Local Notation u0 := (inner_smooth_unit_bump (@euclidean_inner_productP R n)).
Local Notation coef := (@normal_top_coefficient R h2 n).

(** Source for [subgraph_current_bump]: the cutoff u_r(x) = u(x / r)
    of Federer 3.1.13, p. 224, centred at 0, used to test T in 4.5.9,
    p. 482.  Definition. *)
Definition subgraph_current_bump (r : R) (x : Z) : R :=
  norm_scaled_unit_bump u0 0 r x.

(** Source for [subgraph_current_bump_class]: u_r is of class infinity
    on R^n, Federer 3.1.13, p. 224.  Supporting lemma for 4.5.9,
    p. 482. *)
Lemma subgraph_current_bump_class r k :
  norm_class hNZ hAbs (fun _ => True) (subgraph_current_bump r) k.
Proof.
exact: (@norm_scaled_unit_bump_smooth R Z NZ hNZ u0 0 r
  (fun j => @ContinuousMultilinear.space R j Z R^o NZ
    (fun t : R^o => `|t|) hNZ hAbs)
  (fun j => @ContinuousMultilinear.evaluation R j Z R^o NZ
    (fun t : R^o => `|t|) hNZ hAbs)
  (fun j => @ContinuousMultilinear.norm R j Z R^o NZ
    (fun t : R^o => `|t|) hNZ hAbs)
  (fun j => @ContinuousMultilinear.laws R j Z R^o NZ
    (fun t : R^o => `|t|) hNZ hAbs)
  (fun i => @NormUnitBump.smooth R Z NZ (@euclidean_inner_product R n) hNZ
    (inner_product_squared_norm_specification
      (@euclidean_inner_productP R n)) _ _ _
    (fun j => @ContinuousMultilinear.laws R j Z R^o NZ
      (fun t : R^o => `|t|) hNZ hAbs) i) k).
Qed.

(** Source for [subgraph_current_bump_laws]: 0 <= u_r <= 1, u_r = 1 on
    B(0, r) and u_r = 0 off B(0, 2 r), Federer 3.1.13, p. 224.
    Supporting lemma for 4.5.9, p. 482. *)
Lemma subgraph_current_bump_laws r x : 0 < r ->
  [/\ 0 <= subgraph_current_bump r x <= 1,
    NZ x <= r -> subgraph_current_bump r x = 1 &
    2 * r <= NZ x -> subgraph_current_bump r x = 0].
Proof.
move=> hr; have hmu := inner_smooth_unit_bump_laws
  (@euclidean_inner_productP R n).
have hx : NZ (x - 0) = NZ x by rewrite subr0.
split; first exact: (norm_scaled_unit_bump_range hmu 0 r x).
  by rewrite -hx; exact: (norm_scaled_unit_bump_inner hNZ hmu (s := 0) hr).
by rewrite -hx; exact: (norm_scaled_unit_bump_outer hNZ hmu (s := 0) hr).
Qed.

(** Source for [subgraph_current_bump_test]: the form u_r Omega belongs
    to D^n(R^n) and <e_1 ^ ... ^ e_n, u_r(y) Omega> = u_r(y), Federer
    4.1.1, p. 344, 4.3.1, p. 437 (<e_1 ^ ... ^ e_n, Omega> = 1) and
    3.1.13, p. 224; used to test T in 4.5.9, p. 482.  Supplied proof
    detail. *)
Lemma subgraph_current_bump_test r : 0 < r ->
  exists phi : DT, forall y, coef phi y = subgraph_current_bump r y.
Proof.
move=> hr.
pose L := scalar_coefficient_linear_map Omega.
have hL : norm_bounded_linear (fun t : R^o => `|t|) NA L.
  exists (NA Omega); split; first exact: real_seminorm_nonnegative hNA.1 _.
  move=> t; rewrite /L /=.
  change (NA (t *: Omega) <= NA Omega * `|t|).
  by rewrite (real_seminorm_scale hNA.1) mulrC.
have hc : norm_class_all_orders hNZ hNA setT
    (fun x => L (subgraph_current_bump r x)).
  move=> k; apply: (@norm_class_postcompose_linear R Z R^o _ NZ _ NA
    hNZ hAbs hNA setT _ L k hL).
  exact: subgraph_current_bump_class.
have [g hg] := smooth_function_evaluation_surjective hEZ hc.
have hK := @euclidean_norm_closed_ball_compact R n (0 : ZT) (2 * r).
pose Ks := @Build_smooth_compact_set R Z NZ hNZ setT
  (metric_closed_ball (0 : ZT) (2 * r)) (fun _ _ => I) hK.
have [phi hphi] : exists phi : DT, smooth_test_inclusion hEZ phi = g.
  apply: (subspace_representation_full (smooth_test_space_laws hEZ)).
  exists Ks; apply/(smooth_function_compact_support_iff hEZ Ks g) => x hx.
  rewrite hg // /L /=.
  have [_ _ ->] := subgraph_current_bump_laws x hr; first by rewrite scale0r.
  rewrite leNgt; apply/negP => hlt; apply: hx.
  change (NZ (0 - x) <= 2 * r).
  by rewrite sub0r (real_seminorm_negate hNZ.1); exact: ltW.
exists phi => y.
rewrite /normal_top_coefficient /= hphi hg // /L /= linearZ /=.
rewrite MultivectorDual.laws /normal_top_unit_vector.
by rewrite slice_rectifiable_top_unit_pairing; exact: mulr1.
Qed.

End SubgraphCurrentBumpTest.
