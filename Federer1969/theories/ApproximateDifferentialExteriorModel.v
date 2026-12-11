(** Federer (1969), 4.1.30, p. 388:
    the actual approximate differential has a linear
    representative on its exact tangent domain.
    Derive this from the already proved uniqueness
    in 3.2.16, p. 253; expose no selected model. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP PartialFunctionUP MeasureUP
  MeasureApproximateTangentUP MeasureApproximateDifferentialUP
  MeasureApproximateDifferentialUniqueness PartialExteriorMapUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [measure_approximate_differential_partial_linear_model]:
    the linearity on the actual approximate tangent
    cone implicit in Lambda_m ap Dg,
    4.1.30, p. 388. Undefined points and
    off-cone values are unchanged. *)
Theorem measure_approximate_differential_partial_linear_model
    (R:realType) (X Y:lmodType R) (NX:X->R) (NY:Y->R)
    (hNX:is_real_norm NX) (hNY:is_real_norm NY)
    (mu:set X->\bar R) m (f:partial_function X Y) a
    (d:partial_function X Y):
  is_measure mu->
  is_measure_approximate_differential NY hNX mu m f a d->
  has_partial_linear_representative d.
Proof.
move=>hMu hApprox.
have[D hD]:=hApprox.1.
exists D=>v w hGraph.
have[hV [E [hE hValue]]]:=(hApprox.2 v w).1 hGraph.
have hSame:=@measure_approximate_linear_maps_agree_on_cone R X Y NX NY hNX hNY
  mu m f a D E hMu hD hE v hV.
exact:eq_trans hSame hValue.
Qed.
