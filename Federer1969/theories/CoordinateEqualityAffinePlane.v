(** Federer (1969), 4.1.32, p. 393: distinct
    coordinate orders meet on an affine (m-1)-plane.
    The actual diagonal x_i=x_k is the image of an
    injective linear coordinate map from R^(m-1), using
    the preceding image-dimension theorem of 1.6.2.
    The map is an existence witness only; no preferred
    plane coordinates are exposed.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom ModuleQuotient FiniteCoordinates GrassmannAbbreviations
  EuclideanInnerProduct GrassmannSubspaces GrassmannHomogeneousSpace
  AffineSubspaceSpace.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [coordinate_equality_affine_plane]: the
    original set {x:x_i=x_k}, for distinct coordinates,
    is an affine hyperplane. This supplies the exact
    support-plane containment used in 4.1.32, p. 393,
    from the linear image laws of 1.6.2, p. 24. *)
Theorem coordinate_equality_affine_plane (R:realType) m (i k:'I_m.+1):
  i!=k->@is_affine_subspace_dim R (R_n R m.+1) m
    [set x:R_n R m.+1|x i=x k].
Proof.
move=>hik.
have[l hl]:exists l:'I_m,lift k l = i.
  case:(unliftP k i)=>[l hL|hEqual].
  - by exists l.
  - by rewrite hEqual eqxx in hik.
pose F (z:R_n R m):R_n R m.+1:=
  [ffun r=>match unlift k r with Some s=>z s|None=>z l end].
have hLinear:linear F.
  move=>a x y;apply/ffunP=>r;rewrite /F !ffunE.
  by case:(unlift k r)=>[s|];rewrite ?ffunE.
pose f:=@HomMap R (R_n R m) (R_n R m.+1) F (introT (asboolP _) hLinear).
pose G (x:R_n R m.+1):R_n R m:=[ffun s=>x (lift k s)].
have hCancel:cancel f G.
  move=>z;apply/ffunP=>s;by rewrite /G /f /F !ffunE liftK.
have hRange x:(exists z,f z=x)<->x i=x k.
  split.
  - move=>[z <-].
    by rewrite -hl /f /F !ffunE liftK unlift_none.
  - move=>hx;exists (G x);apply/ffunP=>r.
    case:(unliftP k r)=>[s ->|->].
    + by rewrite /f /F /G !ffunE liftK /= ?ffunE.
    + by rewrite /f /F /G !ffunE unlift_none /= ?ffunE hl hx.
pose W:=@linear_image_grassmann R (R_n R m) (R_n R m.+1) m
  (@coordinate_basis R m) (@coordinate_basisP R m) (hom_as_linear f) (can_inj hCancel).
exists 0,W;apply/seteqP;split=>x hx.
- change (grassmann_val W (x-0)).
  rewrite subr0 /W linear_image_grassmannE;exact:(hRange x).2 hx.
- change (grassmann_val W (x-0)) in hx.
  rewrite subr0 /W linear_image_grassmannE in hx;exact:(hRange x).1 hx.
Qed.
