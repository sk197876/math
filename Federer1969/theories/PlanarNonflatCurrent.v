(** Federer (1969), 4.1.31, p.390:
    the full original planar nonflat example.
    Its independent action specification and opaque
    value expose the printed derivative-integral,
    signed endpoints, zero boundary, exact unit
    segment support and failure of local
    flatness. All construction choices remain
    behind the proved existence and opaque seal. *)
From Federer Require Export PlanarNonflatGeometry PlanarNonflatCoordinates
  PlanarNonflatCurrentUP PlanarNonflatCurrentSealed PlanarNonflatCurrentAction
  PlanarNonflatCurrentBoundary PlanarNonflatCurrentSupport
  PlanarNonflatCurrentNotFlat PlanarNonflatCurrentLaws.
