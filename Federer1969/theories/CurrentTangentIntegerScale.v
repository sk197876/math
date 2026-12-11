(** Federer (1969), 4.3.17(1), p. 457. Natural multiplicity of
    the one oriented cell scales its actual local flat limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces CurrentMassSealed CurrentMassBasic
  CurrentSupportExtensionality IntegralCurrentUnionInclusions
  CurrentTangentLocalFlat CurrentTangentRescaling
  CurrentMassFiniteAlgebra IntegralCurrentUnionGroups TopologicalGroupUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentIntegerScale.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Limit := (@is_current_local_flat_limit_at_infinity R h2 n m).
Variable b : X.
Local Notation Rescale r hr T := (@current_tangent_rescale R h2 n m b r hr T).

(** Source for [current_tangent_rescale_scalar]:
    Rescaling commutes with the scalar multiplicity in the polyhedral case
    of 4.3.17(1), p. 457. *)
Lemma current_tangent_rescale_scalar (T : C) r (hr : 0 < r) c :
  Rescale r hr (c *: T) = c *: Rescale r hr T.
Proof.
have h := @current_tangent_rescale_linear R h2 n m b r hr c T 0.
by rewrite current_tangent_rescale_zero !addr0 in h.
Qed.

(** Source for [current_tangent_zero_limit]:
    The zero coefficient contributes the zero local flat limit in the
    weighted cell case of 4.3.17(1), p. 457. *)
Lemma current_tangent_zero_limit : Limit (fun _ _ => 0) 0.
Proof.
move=> W _ _ eps hE.
exists 1; split; first exact: ltr01.
move=> r hr _; rewrite subrr.
apply: (@current_local_flat_near_rectifiable R h2 n m W eps 0 0).
- exact: (subgroup_unit (@rectifiable_current_union_subgroup R h2 n m
    Full hFull)).
- by rewrite (@current_mass_zero R h2 n m Full hFull) lte_fin.
rewrite subrr=> x hx.
exact: False_rect _ ((@current_empty_support_iff_zero R h2 n m
  Full hFull 0).2 erefl x hx).
Qed.

(** Source for [current_tangent_natural_cell_limit]:
    The natural cell coefficient in 4.1.32 scales the exact local flat limit
    on p. 457 by that same coefficient. *)
Theorem current_tangent_natural_cell_limit (T P : C) :
  Limit (fun r hr => Rescale r hr T) P -> forall q : nat,
  Limit (fun r hr => Rescale r hr (q%:R *: T)) (q%:R *: P).
Proof.
move=> hL.
elim=> [|q hQ].
- rewrite !scale0r; move=> W hW hC eps he.
  have [L [hPos hN]] := @current_tangent_zero_limit W hW hC eps he.
  exists L; split=> // r hr hLr.
  by rewrite current_tangent_rescale_zero; exact: hN r hr hLr.
have h := @current_local_flat_limit_add R h2 n m
  (fun r hr => Rescale r hr (q%:R *: T)) (fun r hr => Rescale r hr T)
  (q%:R *: P) P hQ hL.
have eQ (S : C) : q.+1%:R *: S = q%:R *: S + S.
  by rewrite -[q.+1]addn1 natrD scalerDl scale1r.
rewrite (eQ P).
move=> W hW hC eps he.
have [L [hPos hN]] := h W hW hC eps he.
exists L; split=> // r hr hLr.
have e := @current_tangent_rescale_linear R h2 n m b r hr 1 (q%:R *: T) T.
by rewrite !scale1r in e; rewrite (eQ T) e; exact: hN r hr hLr.
Qed.
End CurrentTangentIntegerScale.
