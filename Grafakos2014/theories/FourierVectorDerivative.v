(** Grafakos (2014), Proposition 2.2.11(9), in the componentwise
    form used in Kolasiński, MK2 §6.22. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import Hom InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormDifferentialUP NormClassOneUP NormClassOneLinearPostcompose
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  FieldCoordinateFunctional EllipticLegendreSufficiency CircularTrigonometrySealed.
From Grafakos2014 Require Import FourierDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierVectorDerivative.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation Pc := (@field_coordinate_functional R k).
Local Notation tau := (2 * @CircularTrigonometry.half_period R).
Local Notation hat := (@grafakos_fourier_real_function R m).

Definition grafakos_fourier_vector_function (f : X -> Y) (xi : X) : Y * Y :=
  ([ffun l => (hat (fun x => f x l) xi).1], [ffun l => (hat (fun x => f x l) xi).2]).

Theorem grafakos_2_2_11_vector_coordinate (K : set X) (f : X -> Y) (Df : X -> Hom X Y) :
  compact [set x : T | K x] ->
  is_norm_class_one_field NX NY setT f Df ->
  (forall x, ~ K x -> f x = 0) ->
  forall (j : 'I_m) xi,
    grafakos_fourier_vector_function (fun x => Df x (@coordinate_basis R m j)) xi =
    let z := grafakos_fourier_vector_function f xi in
    ((- (tau * xi j)) *: z.2, (tau * xi j) *: z.1).
Proof.
move=> hK hf hOff j xi.
have hCoordinate l : is_norm_class_one_field NX NS setT (fun x => f x l)
    (fun x => hom_comp (Pc l) (Df x)).
  apply: (@norm_class_one_linear_postcompose R X Y R^o NX NY NS GX GS
    setT f Df (Pc l) hf).
  exists 1; split; first exact: ler01.
  move=> y; rewrite mul1r.
  exact: legendre_coordinate_le_norm.
have hOffCoordinate l x : ~ K x -> f x l = 0 by move=> hx; rewrite hOff // ffunE.
have hScalar l := @grafakos_2_2_11_compact_coordinate R m K (fun x => f x l)
  (fun x => hom_comp (Pc l) (Df x)) hK (hCoordinate l) (hOffCoordinate l) j xi.
rewrite /grafakos_fourier_vector_function /=; congr (_, _);
  apply/ffunP=> l; rewrite !ffunE.
- exact (congr1 fst (hScalar l)).
- exact (congr1 snd (hScalar l)).
Qed.
End FourierVectorDerivative.
