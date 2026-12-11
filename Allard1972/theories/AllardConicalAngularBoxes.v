(** Allard (1972), end of the proof of 5.2(2)(b),
    p. 447. Rectangular coordinate windows on the
    unit sphere are positivity sets of smooth
    nonnegative degree-zero functions off the origin.
    These angular sets supply the cone cuts in the
    passage to all Borel sets. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates HilbertFormCompactness Hom TensorUP InnerNormalization InnerNormalizationSmooth
  RealNormUP NormRegularity NormRegularityOperations NormRegularityLinearMaps
  NormRegularityBilinear NormOpenDomainLaws
  NormDifferentialUP EuclideanScalarCoordinateMaps ContinuousMultilinearSealed
  FlatExponentialSealed FlatExponentialSmooth FlatExponentialOrder.
From Allard Require Import AllardConicalAngularDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalAngularBoxes.
Variables (R : realType) (n : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation nz := [set x : E | x != 0].
Local Notation direction := (inner_normalize IP).
Local Notation bump := (@FlatExponential.value R).
Variables (lower upper : 'I_n -> R).

Definition allard_5_2_2_angular_box (x : E) :=
  \prod_i (bump (direction x i-lower i) * bump (upper i-direction x i)).

Lemma allard_5_2_2_angular_box_scale (x : E) (t : R) : 0 < t ->
  allard_5_2_2_angular_box (t *: x) = allard_5_2_2_angular_box x.
Proof. by move=> t0; rewrite /allard_5_2_2_angular_box (@allard_5_2_2_radial_direction R n x t t0). Qed.

Lemma allard_5_2_2_angular_box_nonnegative (x : E) :
  0 <= allard_5_2_2_angular_box x.
Proof.
rewrite /allard_5_2_2_angular_box; apply: prodr_ge0=> i _.
exact: mulr_ge0 (flat_exponential_nonnegative _) (flat_exponential_nonnegative _).
Qed.

Lemma allard_5_2_2_angular_box_positive (x : E) :
  0 < allard_5_2_2_angular_box x <-> forall i, lower i < direction x i < upper i.
Proof.
split.
- move=> positive i.
  have factor : bump (direction x i-lower i) * bump (upper i-direction x i) != 0.
    apply/negP=> h; have zero : allard_5_2_2_angular_box x = 0.
      rewrite /allard_5_2_2_angular_box; apply/eqP/prodf_eq0; by exists i.
    by move: positive; rewrite zero ltxx.
  move: factor; rewrite mulf_eq0 negb_or=> /andP [l u].
  have l0 : 0 < bump (direction x i-lower i) by rewrite lt_neqAle eq_sym l flat_exponential_nonnegative.
  have u0 : 0 < bump (upper i-direction x i) by rewrite lt_neqAle eq_sym u flat_exponential_nonnegative.
  by move: l0 u0; rewrite !flat_exponential_positive !subr_gt0=> -> ->.
- move=> ranges; rewrite /allard_5_2_2_angular_box; apply: prodr_gt0=> i _.
  have [l u] := andP (ranges i).
  by apply: mulr_gt0; rewrite flat_exponential_positive subr_gt0.
Qed.

Theorem allard_5_2_2_angular_box_smooth :
  norm_class_all_orders hN hAbs nz allard_5_2_2_angular_box.
Proof.
move=> j.
have interior x : nz x -> norm_domain_interior N nz x.
  move=> hx; exists (N x); split; first by rewrite inner_norm_gt0.
  move=> v near; apply/eqP=> zero.
  have equal : v = -x by have := congr1 (fun w => -x+w) zero; rewrite addrA addNr add0r addr0.
  by move: near; rewrite equal inner_normN ltxx.
pose Id := hom_of_linear (linear_id E).
have bounded_id : norm_bounded_linear N N Id.
  by exists 1; split; [exact: ler01 | move=> x; rewrite hom_of_linearE mul1r].
have class_dir : norm_class hN hN nz direction j.
  apply: inner_normalize_norm_class; last by move=> x.
  exact: (@norm_class_linear R E E N N hN hN nz Id j interior bounded_id).
have class_coordinate i : norm_class hN hAbs nz (fun x => direction x i) j.
  exact: (@norm_class_postcompose_linear R E E R^o N N abs hN hN hAbs nz direction
    (euclidean_scalar_coordinate_map i) j (euclidean_scalar_coordinate_bounded i) class_dir).
have class_bump : norm_class hAbs hAbs setT bump j.
  exact: (@flat_exponential_class_infinity R _ _ _
    (fun p => @ContinuousMultilinear.laws R p R^o R^o abs abs hAbs hAbs) j).
have factor_smooth i : norm_class hN hAbs nz
    (fun x => bump (direction x i-lower i) * bump (upper i-direction x i)) j.
  have constant c : norm_class hN hAbs nz (fun _=>c) j.
    exact: (@norm_class_constant R E R^o N abs hN hAbs nz c j interior).
  apply: norm_class_scalar_product.
  - exact: (norm_class_compose_on (fun _ _ => Logic.I)
      (norm_class_subtract (class_coordinate i) (constant (lower i))) class_bump).
  - exact: (norm_class_compose_on (fun _ _ => Logic.I)
      (norm_class_subtract (constant (upper i)) (class_coordinate i)) class_bump).
have finite (s : seq 'I_n) : norm_class hN hAbs nz
    (fun x => \prod_(i <- s) (bump (direction x i-lower i) * bump (upper i-direction x i))) j.
  elim: s=> [|i s ih].
  - have -> : (fun x : E => \prod_(i <- [::]) (bump (direction x i-lower i) * bump (upper i-direction x i))) =
        (fun _ => (1 : R^o)) by apply: funext=> x; rewrite big_nil.
    exact: (@norm_class_constant R E R^o N abs hN hAbs nz 1 j interior).
  - have -> : (fun x : E => \prod_(i' <- i::s) (bump (direction x i'-lower i') * bump (upper i'-direction x i'))) =
        (fun x => (bump (direction x i-lower i) * bump (upper i-direction x i)) *
          (\prod_(i' <- s) (bump (direction x i'-lower i') * bump (upper i'-direction x i')))) by apply: funext=> x; rewrite big_cons.
    exact: (norm_class_scalar_product (factor_smooth i) ih).
have -> : allard_5_2_2_angular_box = (fun x =>
    \prod_(i <- enum 'I_n) (bump (direction x i-lower i) * bump (upper i-direction x i))).
  by apply: funext=> x; rewrite /allard_5_2_2_angular_box -big_enum.
exact: finite.
Qed.

End ConicalAngularBoxes.
