/** @file
  This driver constructs User space wrappers for the EFI_*_PROTOCOLs.

  Copyright (c) 2024 - 2025, Mikhail Krichanov. All rights reserved.
  SPDX-License-Identifier: BSD-3-Clause

**/

#include "UserSpace.h"

EFI_STATUS
EFIAPI
UserSpaceBlockIoReset (
  IN EFI_BLOCK_IO_PROTOCOL  *This,
  IN BOOLEAN                ExtendedVerification
  )
{
  return SysCall (
           SysCallBlockIoReset,
           2,
           This,
           ExtendedVerification
           );
}

EFI_STATUS
EFIAPI
UserSpaceBlockIoRead (
  IN  EFI_BLOCK_IO_PROTOCOL  *This,
  IN  UINT32                 MediaId,
  IN  EFI_LBA                Lba,
  IN  UINTN                  BufferSize,
  OUT VOID                   *Buffer
  )
{
  return SysCall (
           SysCallBlockIoRead,
           5,
           This,
           MediaId,
           BufferSize,
           Buffer,
           Lba
           );
}

EFI_STATUS
EFIAPI
UserSpaceBlockIoWrite (
  IN EFI_BLOCK_IO_PROTOCOL  *This,
  IN UINT32                 MediaId,
  IN EFI_LBA                Lba,
  IN UINTN                  BufferSize,
  IN VOID                   *Buffer
  )
{
  return SysCall (
           SysCallBlockIoWrite,
           5,
           This,
           MediaId,
           BufferSize,
           Buffer,
           Lba
           );
}

EFI_STATUS
EFIAPI
UserSpaceBlockIoFlush (
  IN EFI_BLOCK_IO_PROTOCOL  *This
  )
{
  return SysCall (
           SysCallBlockIoFlush,
           1,
           This
           );
}

EFI_STATUS
EFIAPI
UserSpaceDiskIoRead (
  IN  EFI_DISK_IO_PROTOCOL  *This,
  IN  UINT32                MediaId,
  IN  UINT64                Offset,
  IN  UINTN                 BufferSize,
  OUT VOID                  *Buffer
  )
{
  return SysCall (
           SysCallDiskIoRead,
           5,
           This,
           MediaId,
           BufferSize,
           Buffer,
           Offset
           );
}

EFI_STATUS
EFIAPI
UserSpaceDiskIoWrite (
  IN EFI_DISK_IO_PROTOCOL  *This,
  IN UINT32                MediaId,
  IN UINT64                Offset,
  IN UINTN                 BufferSize,
  IN VOID                  *Buffer
  )
{
  return SysCall (
           SysCallDiskIoWrite,
           5,
           This,
           MediaId,
           BufferSize,
           Buffer,
           Offset
           );
}

INTN
EFIAPI
UserSpaceUnicodeStriColl (
  IN EFI_UNICODE_COLLATION_PROTOCOL  *This,
  IN CHAR16                          *Str1,
  IN CHAR16                          *Str2
  )
{
  return (INTN)SysCall (
                 SysCallUnicodeStriColl,
                 3,
                 This,
                 Str1,
                 Str2
                 );
}

BOOLEAN
EFIAPI
UserSpaceUnicodeMetaiMatch (
  IN EFI_UNICODE_COLLATION_PROTOCOL  *This,
  IN CHAR16                          *String,
  IN CHAR16                          *Pattern
  )
{
  return (BOOLEAN)SysCall (
                    SysCallUnicodeMetaiMatch,
                    3,
                    This,
                    String,
                    Pattern
                    );
}

VOID
EFIAPI
UserSpaceUnicodeStrLwr (
  IN     EFI_UNICODE_COLLATION_PROTOCOL  *This,
  IN OUT CHAR16                          *Str
  )
{
  SysCall (
    SysCallUnicodeStrLwr,
    2,
    This,
    Str
    );
}

VOID
EFIAPI
UserSpaceUnicodeStrUpr (
  IN     EFI_UNICODE_COLLATION_PROTOCOL  *This,
  IN OUT CHAR16                          *Str
  )
{
  SysCall (
    SysCallUnicodeStrUpr,
    2,
    This,
    Str
    );
}

VOID
EFIAPI
UserSpaceUnicodeFatToStr (
  IN  EFI_UNICODE_COLLATION_PROTOCOL  *This,
  IN  UINTN                           FatSize,
  IN  CHAR8                           *Fat,
  OUT CHAR16                          *String
  )
{
  SysCall (
    SysCallUnicodeFatToStr,
    4,
    This,
    FatSize,
    Fat,
    String
    );
}

BOOLEAN
EFIAPI
UserSpaceUnicodeStrToFat (
  IN  EFI_UNICODE_COLLATION_PROTOCOL  *This,
  IN  CHAR16                          *String,
  IN  UINTN                           FatSize,
  OUT CHAR8                           *Fat
  )
{
  return (BOOLEAN)SysCall (
                    SysCallUnicodeStrToFat,
                    4,
                    This,
                    String,
                    FatSize,
                    Fat
                    );
}

EFI_STATUS
EFIAPI
UserSpacePciPollMem (
  IN  EFI_PCI_IO_PROTOCOL        *This,
  IN  EFI_PCI_IO_PROTOCOL_WIDTH  Width,
  IN  UINT8                      BarIndex,
  IN  UINT64                     Offset,
  IN  UINT64                     Mask,
  IN  UINT64                     Value,
  IN  UINT64                     Delay,
  OUT UINT64                     *Result
  )
{
  return SysCall (
           SysCallPciPollMem,
           8,
           This,
           Width,
           BarIndex,
           Offset,
           Mask,
           Value,
           Delay,
           Result
           );
}

EFI_STATUS
EFIAPI
UserSpacePciPollIo (
  IN  EFI_PCI_IO_PROTOCOL        *This,
  IN  EFI_PCI_IO_PROTOCOL_WIDTH  Width,
  IN  UINT8                      BarIndex,
  IN  UINT64                     Offset,
  IN  UINT64                     Mask,
  IN  UINT64                     Value,
  IN  UINT64                     Delay,
  OUT UINT64                     *Result
  )
{
  return SysCall (
           SysCallPciPollIo,
           8,
           This,
           Width,
           BarIndex,
           Offset,
           Mask,
           Value,
           Delay,
           Result
           );
}

EFI_STATUS
EFIAPI
UserSpacePciMemRead (
  IN  EFI_PCI_IO_PROTOCOL        *This,
  IN  EFI_PCI_IO_PROTOCOL_WIDTH  Width,
  IN  UINT8                      BarIndex,
  IN  UINT64                     Offset,
  IN  UINTN                      Count,
  OUT VOID                       *Buffer
  )
{
  return SysCall (
           SysCallPciMemRead,
           6,
           This,
           Width,
           BarIndex,
           Offset,
           Count,
           Buffer
           );
}

EFI_STATUS
EFIAPI
UserSpacePciMemWrite (
  IN EFI_PCI_IO_PROTOCOL        *This,
  IN EFI_PCI_IO_PROTOCOL_WIDTH  Width,
  IN UINT8                      BarIndex,
  IN UINT64                     Offset,
  IN UINTN                      Count,
  IN VOID                       *Buffer
  )
{
  return SysCall (
           SysCallPciMemWrite,
           6,
           This,
           Width,
           BarIndex,
           Offset,
           Count,
           Buffer
           );
}

EFI_STATUS
EFIAPI
UserSpacePciIoRead (
  IN  EFI_PCI_IO_PROTOCOL        *This,
  IN  EFI_PCI_IO_PROTOCOL_WIDTH  Width,
  IN  UINT8                      BarIndex,
  IN  UINT64                     Offset,
  IN  UINTN                      Count,
  OUT VOID                       *Buffer
  )
{
  return SysCall (
           SysCallPciIoRead,
           6,
           This,
           Width,
           BarIndex,
           Offset,
           Count,
           Buffer
           );
}

EFI_STATUS
EFIAPI
UserSpacePciIoWrite (
  IN EFI_PCI_IO_PROTOCOL        *This,
  IN EFI_PCI_IO_PROTOCOL_WIDTH  Width,
  IN UINT8                      BarIndex,
  IN UINT64                     Offset,
  IN UINTN                      Count,
  IN VOID                       *Buffer
  )
{
  return SysCall (
           SysCallPciIoWrite,
           6,
           This,
           Width,
           BarIndex,
           Offset,
           Count,
           Buffer
           );
}

EFI_STATUS
EFIAPI
UserSpacePciConfigRead (
  IN  EFI_PCI_IO_PROTOCOL        *This,
  IN  EFI_PCI_IO_PROTOCOL_WIDTH  Width,
  IN  UINT32                     Offset,
  IN  UINTN                      Count,
  OUT VOID                       *Buffer
  )
{
  return SysCall (
           SysCallPciConfigRead,
           5,
           This,
           Width,
           Offset,
           Count,
           Buffer
           );
}

EFI_STATUS
EFIAPI
UserSpacePciConfigWrite (
  IN EFI_PCI_IO_PROTOCOL        *This,
  IN EFI_PCI_IO_PROTOCOL_WIDTH  Width,
  IN UINT32                     Offset,
  IN UINTN                      Count,
  IN VOID                       *Buffer
  )
{
  return SysCall (
           SysCallPciConfigWrite,
           5,
           This,
           Width,
           Offset,
           Count,
           Buffer
           );
}

EFI_STATUS
EFIAPI
UserSpacePciCopyMem (
  IN EFI_PCI_IO_PROTOCOL        *This,
  IN EFI_PCI_IO_PROTOCOL_WIDTH  Width,
  IN UINT8                      DestBarIndex,
  IN UINT64                     DestOffset,
  IN UINT8                      SrcBarIndex,
  IN UINT64                     SrcOffset,
  IN UINTN                      Count
  )
{
  return SysCall (
           SysCallPciCopyMem,
           7,
           This,
           Width,
           DestBarIndex,
           DestOffset,
           SrcBarIndex,
           SrcOffset,
           Count
           );
}

EFI_STATUS
EFIAPI
UserSpacePciMap (
  IN     EFI_PCI_IO_PROTOCOL            *This,
  IN     EFI_PCI_IO_PROTOCOL_OPERATION  Operation,
  IN     VOID                           *HostAddress,
  IN OUT UINTN                          *NumberOfBytes,
  OUT    EFI_PHYSICAL_ADDRESS           *DeviceAddress,
  OUT    VOID                           **Mapping
  )
{
  return SysCall (
           SysCallPciMap,
           6,
           This,
           Operation,
           HostAddress,
           NumberOfBytes,
           DeviceAddress,
           Mapping
           );
}

EFI_STATUS
EFIAPI
UserSpacePciUnmap (
  IN EFI_PCI_IO_PROTOCOL  *This,
  IN VOID                 *Mapping
  )
{
  return SysCall (
           SysCallPciUnmap,
           2,
           This,
           Mapping
           );
}

EFI_STATUS
EFIAPI
UserSpacePciAllocateBuffer (
  IN  EFI_PCI_IO_PROTOCOL  *This,
  IN  EFI_ALLOCATE_TYPE    Type,
  IN  EFI_MEMORY_TYPE      MemoryType,
  IN  UINTN                Pages,
  OUT VOID                 **HostAddress,
  IN  UINT64               Attributes
  )
{
  return SysCall (
           SysCallPciAllocateBuffer,
           6,
           This,
           Type,
           MemoryType,
           Pages,
           HostAddress,
           Attributes
           );
}

EFI_STATUS
EFIAPI
UserSpacePciFreeBuffer (
  IN EFI_PCI_IO_PROTOCOL  *This,
  IN UINTN                Pages,
  IN VOID                 *HostAddress
  )
{
  return SysCall (
           SysCallPciFreeBuffer,
           3,
           This,
           Pages,
           HostAddress
           );
}

EFI_STATUS
EFIAPI
UserSpacePciFlush (
  IN EFI_PCI_IO_PROTOCOL  *This
  )
{
  return SysCall (
           SysCallPciFlush,
           1,
           This
           );
}

EFI_STATUS
EFIAPI
UserSpacePciGetLocation (
  IN  EFI_PCI_IO_PROTOCOL  *This,
  OUT UINTN                *SegmentNumber,
  OUT UINTN                *BusNumber,
  OUT UINTN                *DeviceNumber,
  OUT UINTN                *FunctionNumber
  )
{
  return SysCall (
           SysCallPciGetLocation,
           5,
           This,
           SegmentNumber,
           BusNumber,
           DeviceNumber,
           FunctionNumber
           );
}

EFI_STATUS
EFIAPI
UserSpacePciAttributes (
  IN  EFI_PCI_IO_PROTOCOL                      *This,
  IN  EFI_PCI_IO_PROTOCOL_ATTRIBUTE_OPERATION  Operation,
  IN  UINT64                                   Attributes,
  OUT UINT64                                   *Result OPTIONAL
  )
{
  return SysCall (
           SysCallPciAttributes,
           4,
           This,
           Operation,
           Attributes,
           Result
           );
}

EFI_STATUS
EFIAPI
UserSpacePciGetBarAttributes (
  IN  EFI_PCI_IO_PROTOCOL  *This,
  IN  UINT8                BarIndex,
  OUT UINT64               *Supports OPTIONAL,
  OUT VOID                 **Resources OPTIONAL
  )
{
  return SysCall (
           SysCallPciGetBarAttributes,
           4,
           This,
           BarIndex,
           Supports,
           Resources
           );
}

EFI_STATUS
EFIAPI
UserSpacePciSetBarAttributes (
  IN     EFI_PCI_IO_PROTOCOL  *This,
  IN     UINT64               Attributes,
  IN     UINT8                BarIndex,
  IN OUT UINT64               *Offset,
  IN OUT UINT64               *Length
  )
{
  return SysCall (
           SysCallPciSetBarAttributes,
           5,
           This,
           Attributes,
           BarIndex,
           Offset,
           Length
           );
}
