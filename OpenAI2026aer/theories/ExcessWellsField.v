(** OpenAI (2026), Section 5.3.
    Spatial regularity of the scalar and vector height tests. *)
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

From Allard Require Import AllardHomInnerProduct.
From OpenAI2026aer Require Import HeightCalculus ExcessMix
  ExcessMixVector ExcessMixLinear ExcessField ExcessMixCompose ExcessWells
  ExcessWellsPure.
From Federer Require Import InnerConvex InnerNormDifferential
  NormDifferentialConvexBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessWellsField.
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
Local Notation mix := (@aer_excess_mix R).
Variable s : R.
Local Notation M := (@aer_excess_moment R n s).
Local Notation V := (@aer_excess_vector R n s).
Local Notation D := (@aer_excess_linear R n s).
Local Notation vec := (@aer_excess_field R n E N).
Local Notation sc := (@aer_excess_field R n R^o abs).
Hypothesis sp : 0 < s.

(** Source for [aer_excess_wells_field]: blueprint ex:new-multipliers.
    Induct on the number of wells, starting with
    the constant square of the radius. *)
Theorem aer_excess_wells_field (W : seq E) :
    uniq W -> sc (M W) (fun z w => 2*B (V W z) w) /\ vec (V W) (D W).
Proof.
elim: W=> [|b U ih] uq.
- have id : (fun z w => 2*B (V [::] z) w) = (fun _ _ => 0).
    by apply: funext=> z; apply: funext=> w; rewrite /= (bil0l (inner_bilinear hB)) mulr0.
  rewrite id; split.
  + exact (@aer_excess_field_constant R n R^o abs GA (s^+2)).
  exact (@aer_excess_field_constant R n E N GN 0).
have [sf dF] := ih (andP uq).2.
have nn := @aer_excess_moment_nonnegative R n s U.
have pos z := @aer_excess_well_denominator R n s sp b U z uq.
split.
- exact (@aer_excess_mix_gradient R n (M U) (V U) b nn pos sf).
exact (@aer_excess_mix_hessian R n (M U) (V U) (D U) b nn pos sf dF).
Qed.

(** Source for [aer_excess_wells_gradient]: blueprint
    eq:ex:multiplier-bounds. The full gradient is used
    in the horizontal height test. *)
Theorem aer_excess_wells_gradient (W : seq E) :
    uniq W -> exists (F : E -> H) (L : E -> T),
    [ /\ is_norm_class_one_field N abs setT (M W) F,
      is_norm_class_one_field N N setT (fun z => 2 *: V W z) L,
      forall z w, F z w = B (2 *: V W z) w &
      forall z w, L z w = 2 *: D W z w ].
Proof.
move=> uq.
have [[F [df first]] dv] := aer_excess_wells_field uq.
have [L [dl second]] := @aer_excess_field_product R n E N GN _ _ _ _
  (@aer_excess_field_constant R n R^o abs GA 2) dv.
exists F,L; split=> //.
- by move=> z w; rewrite first (inner_scalel hB).
by move=> z w; rewrite second scale0r add0r.
Qed.

(** Source for [aer_excess_wells_lipschitz]: blueprint
    eq:ex:multiplier-bounds and pk:reverse.
    The estimate holds on the full normal space. *)
Theorem aer_excess_wells_lipschitz (W : seq E) z y :
    uniq W -> N (V W z-V W y) <= 6*N (z-y).
Proof.
move=> uq.
have [L [dl rule]] := (aer_excess_wells_field uq).2.
have convex : @is_inner_convex R E setT by move=> x p _ _ t tn ts.
apply: (@norm_differential_convex_bound R E E N N GN GN setT setT (V W) 6
  convex (ler0n R 6) _ z y I I)=> x hx.
exists (L x); split; first exact (norm_class_one_differential dl hx).
by move=> w; rewrite rule; exact (@aer_excess_well_derivative R n s sp W x w uq).
Qed.

(** Source for [aer_excess_wells_length]: blueprint pk:reverse. *)
Theorem aer_excess_wells_length (W : seq E) (l : R) x y :
    uniq W -> 0 < l ->
    `|N (V W (l^-1 *: x))/s - N (V W (l^-1 *: y))/s| <=
      6/(l*s)*N (x-y).
Proof.
move=> uq lp.
rewrite -mulrBl normrM normfV (gtr0_norm sp).
have le := aer_excess_wells_lipschitz (l^-1 *: x) (l^-1 *: y) uq.
have step := le_trans (inner_norm_reverse_triangle hB _ _) le.
rewrite -scalerBr inner_normZ (gtr0_norm (ltac:(by rewrite invr_gt0) : 0 < l^-1)) in step.
apply: (le_trans (ler_wpM2r (ltac:(by rewrite invr_ge0 ltW) : 0 <= s^-1) step)).
by rewrite invfM le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End ExcessWellsField.
