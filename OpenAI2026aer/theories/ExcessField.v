(** OpenAI (2026), Section 5.3.
    Composition rules for the height multipliers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom Bilinear InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerCauchy RealNormUP RealMetricBackground
  NormDifferentialUP NormHigherCurveDerivativeUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialDirectional
  NormDifferentialBilinearProduct NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialScalarProduct NormBoundedLinearTopology ProductInnerDifferential
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherScalarQuotient
  ScalarCoefficients RealCurveDerivativeUP RealCurvePolynomialDerivatives.

From OpenAI2026aer Require Import HeightCalculus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessField.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom E R^o).
Local Notation T := (Hom E E).
Local Lemma excess_whole_interior x :
    @norm_domain_interior R E N setT x.
Proof. by exists 1; split=> //; exact: ltr01. Qed.

Section Target.
Variable V : lmodType R.
Variable P : V -> R.
Hypothesis gp : is_real_norm P.

(** Source for [aer_excess_field]: blueprint ex:new-multipliers.
    The second argument gives the values of the
    differential on arbitrary directions. *)
Definition aer_excess_field (f : E -> V) (D : E -> E -> V) :=
  exists L : E -> Hom E V,
    is_norm_class_one_field N P setT f L /\
    forall x y, L x y = D x y.

(** Source for [aer_excess_field_constant]: blueprint ex:new-multipliers. *)
Lemma aer_excess_field_constant (v : V) :
    aer_excess_field (fun _ => v) (fun _ _ => 0).
Proof.
have cv := @norm_class_constant R E V N P GN gp setT v 1
  (fun x _ => excess_whole_interior x).
have [L dl] := (@norm_class_firstP R E V N P GN gp setT _).1 cv.
exists L; split=> // x y.
have actual := @norm_differential_constant R E V N P GN gp setT x v
  (excess_whole_interior x).
by rewrite (norm_differential_unique GN gp (norm_class_one_differential dl I) actual)
  hom_zeroE.
Qed.

(** Source for [aer_excess_field_add]: blueprint ex:new-multipliers. *)
Lemma aer_excess_field_add (f g : E -> V) (F G : E -> E -> V) :
    aer_excess_field f F -> aer_excess_field g G ->
    aer_excess_field (fun x => f x+g x) (fun x y => F x y+G x y).
Proof.
move=> [D [df p]] [J [dg q]].
have cls := (@norm_class_firstP R E V N P GN gp setT).
have cf := (cls f).2 (ex_intro _ _ df).
have cg := (cls g).2 (ex_intro _ _ dg).
have [L dl] := (cls _).1 (norm_class_add cf cg).
exists L; split=> // x y.
have actual := norm_differential_add gp
  (norm_class_one_differential df (I : setT x))
  (norm_class_one_differential dg (I : setT x)).
by rewrite (norm_differential_unique GN gp (norm_class_one_differential dl I) actual)
  (linD (hom_eval_linear _)) p q.
Qed.

(** Source for [aer_excess_field_product]: blueprint ex:new-multipliers. *)
Lemma aer_excess_field_product (f : E -> R) (F : E -> E -> R)
    (g : E -> V) (G : E -> E -> V) :
    (exists D : E -> H, is_norm_class_one_field N abs setT f D /\
      forall x y, D x y = F x y) ->
    aer_excess_field g G ->
    aer_excess_field (fun x => f x *: g x)
      (fun x y => F x y *: g x + f x *: G x y).
Proof.
move=> [D [df p]] [J [dg q]].
have cls := (@norm_class_firstP R E V N P GN gp setT).
have cf := (@norm_class_firstP R E R^o N abs GN GA setT f).2 (ex_intro _ _ df).
have cg := (cls g).2 (ex_intro _ _ dg).
have [L dl] := (cls _).1 (norm_class_scalar_product cf cg).
exists L; split=> // x y.
have actual := norm_differential_scalar_product GN gp
  (norm_class_one_differential df (I : setT x))
  (norm_class_one_differential dg (I : setT x)).
rewrite (norm_differential_unique GN gp (norm_class_one_differential dl I) actual)
  /scalar_vector_product_linear_term (linD (hom_eval_linear _))
  (linZ (hom_eval_linear _)) hom_compE p q.
by [].
Qed.
End Target.

Local Notation vec := (@aer_excess_field E N).
Local Notation sc := (@aer_excess_field R^o abs).

(** Source for [aer_excess_field_displacement]: blueprint ex:new-multipliers. *)
Lemma aer_excess_field_displacement (b : E) :
    vec (fun x => x-b) (fun _ y => y).
Proof.
have p : @hom_pred R E E id by apply/asboolP.
pose A := @HomMap R E E id p.
have bd : norm_bounded_linear N N A.
  exists 1; split; first exact: ler01.
  by move=> y; rewrite mul1r.
have cl := @norm_class_linear R E E N N GN GN setT A 1
  (fun x _ => excess_whole_interior x) bd.
have [L dl] := (@norm_class_firstP R E E N N GN GN setT _).1 cl.
have linear : vec id (fun _ y => y).
  exists L; split=> // x y.
  have der := @norm_differential_linear R E E N N GN GN setT x A
    (excess_whole_interior x) bd.
  by rewrite (norm_differential_unique GN GN (norm_class_one_differential dl I) der).
have shift := aer_excess_field_add GN linear (aer_excess_field_constant GN (-b)).
have eqn : (fun _ x : E => x+0) = (fun _ x => x).
  by apply: funext=> x; apply: funext=> y; rewrite addr0.
by rewrite eqn in shift.
Qed.

(** Source for [aer_excess_field_distance]: blueprint ex:new-multipliers. *)
Lemma aer_excess_field_distance (b : E) :
    sc (fun x => N (x-b)^+2) (fun x y => 2*B (x-b) y).
Proof.
have [L [dl rule]] := aer_excess_field_displacement b.
have [J [dj eqn]] := aer_square_field dl.
by exists J; split=> // x y; rewrite (eqn x y I) rule.
Qed.

(** Source for [aer_excess_field_quotient]: blueprint ex:new-multipliers. *)
Lemma aer_excess_field_quotient (f g : E -> R) (F G : E -> E -> R) :
    sc f F -> sc g G -> (forall x, 0 < g x) ->
    sc (fun x => f x/g x) (fun x y => (F x y-f x/g x*G x y)/g x).
Proof.
move=> [L [dl p]] [J [dj q]] pos.
have [D [d rule]] := aer_quotient_field dl dj (fun x _ => pos x).
by exists D; split=> // x y; rewrite (rule x y I) p q.
Qed.

(** Source for [aer_excess_field_scalar_product]: blueprint ex:new-multipliers. *)
Lemma aer_excess_field_scalar_product (f g : E -> R) (F G : E -> E -> R) :
    sc f F -> sc g G ->
    sc (fun x => f x*g x) (fun x y => F x y*g x+f x*G x y).
Proof.
move=> first second; exact (@aer_excess_field_product R^o abs GA f F g G first second).
Qed.
End ExcessField.
